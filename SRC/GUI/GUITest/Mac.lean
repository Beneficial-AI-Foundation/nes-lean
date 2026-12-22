import GUI.Mac
import GUITest.Main

/-!
# Tests of `GUI.Mac`: the native menu bar and the open panel

`play` runs `GUI.Mac.runOnMac`, lean-gtk's AppKit loop included, with a made-up AppKit and a user who
follows a list of steps. The made-up AppKit keeps the rules of lean-gtk's `lgtk_appkit.m` that matter
here: a menu goes with its window, a choice carries the number of the menu it was made in, a grey entry
cannot be chosen, one panel at a time, and the window gets no keys while it is open. No Mac is needed,
and none of this shows what the real AppKit does.
-/

namespace GUITest.Mac

open LeanGtk GUI
open GUITest.Main (record geometry)

/-! ## The made-up AppKit -/

/-- What the user sees and has done. -/
structure Desk where
  /-- The time. It passes while the app waits, and with each picture. -/
  now : Nat := 0
  /-- Input records that wait. -/
  records : List ByteArray := []
  /-- The windows so far: width, height and title. The last one is open if `opened`. -/
  windows : Array (Nat × Nat × String) := #[]
  opened : Bool := false
  /-- Pictures shown in the open window. -/
  pictures : Nat := 0
  /-- When each picture of the open window was shown. -/
  times : Array Nat := #[]
  /-- The width in pixels of the picture in the window. -/
  drawn : Nat := 0
  /-- The menus that the open window was given, with their numbers. -/
  menus : Array (UInt64 × Mac.Service.Rows) := #[]
  /-- The number of the open panel. -/
  panel : Option UInt64 := none
  /-- The titles of all panels so far. -/
  panels : Array String := #[]
  /-- What the user did with the panel: the status and path of its answer. -/
  answer : Option (UInt32 × String) := none
  /-- Panels that the app itself took away. -/
  revoked : Nat := 0

/-- One step of the user. -/
inductive Act where
  /-- Look until so many more pictures were shown, or half a second has passed. -/
  | wait (pictures : Nat)
  /-- Choose this entry, with its whole text, in the native menu; `back` menus ago. -/
  | choose (title : String) (back : Nat := 0)
  /-- Press a key and let it go: Apple's key code, its text and the modifiers. -/
  | tap (code : UInt32) (text : String := "") (flags : UInt32 := 0)
  /-- A key that is held: it goes down and repeats three times. -/
  | hold (code : UInt32) (text : String)
  /-- End the panel: 2 is a choice, 3 is Cancel, 4 is a failure. -/
  | answer (status : UInt32) (path : String := "")
  /-- Look at the desk. -/
  | look (what : String) (ok : Desk → Bool)
  /-- Take the window to a screen where a point is `scale` pixels wide. -/
  | move (scale : UInt32)

/-- A key's record. -/
def keyRecord (tag code : UInt32) (text : String) (flags again : UInt32 := 0) : ByteArray :=
  let bytes := record [tag, code, flags, again, 0, 0, 0, 0, 0, 0, text.utf8ByteSize.toUInt32]
  bytes.extract 0 48 ++ text.toUTF8 ++ ⟨.replicate (80 - text.utf8ByteSize) 0⟩

/-- Cmd, as AppKit's flag. -/
def command : UInt32 := 0x100000

/-- Cmd+O. -/
def openKey : Act := .tap 31 "o" command

/-- The present menu's entries: their text, number and whether they can be chosen. -/
def Desk.entries (d : Desk) : List (String × UInt32 × Bool) :=
  (d.menus.back?.map fun (_, rows) => (rows.toList.map (·.2.toList)).flatten).getD []

/-- Whether an entry with this whole text is in the present menu and can be chosen. -/
def Desk.offers (d : Desk) (title : String) : Bool := d.entries.any fun e => e.1 == title && e.2.2

/-- A title is there but grey. -/
def Desk.grey (d : Desk) (title : String) : Bool := d.entries.any fun e => e.1 == title && !e.2.2

/-- What a run left behind. -/
structure Ran where
  desk : Desk
  stats : Mac.Loop.Stats
  /-- The files that were read. -/
  files : List String

/-- Run the app with this user, who quits by closing the window after the last step. A picture takes
the app `cost` nanoseconds, and every wait ends `late` nanoseconds late. With `keep` off lean-gtk talks
to AppKit directly. -/
def play (game : Option String) (acts : List Act) (cost : Nat := 0) (keep : Bool := true)
    (late : Nat := 0) : IO Ran := do
  let desk : IO.Ref Desk ← IO.mkRef {}
  let todo ← IO.mkRef acts
  -- What the present wait goes on until: pictures left and the end of the time.
  let waiting : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
  let files ← IO.mkRef []
  let give := fun (records : List ByteArray) =>
    desk.modify fun d => { d with records := d.records ++ records }
  let keys := fun (records : List ByteArray) => do
    -- The panel has the keyboard while it is open.
    if (← desk.get).panel.isNone then give records
  let act := fun (step : Act) => do
    let d ← desk.get
    match step with
    | .wait pictures => waiting.set (some (pictures, d.now + 500000000))
    | .choose title back =>
      let some (number, rows) := d.menus[d.menus.size - 1 - back]?
        | throw (IO.userError s!"no menu for \"{title}\"")
      let entries := (rows.toList.map (·.2.toList)).flatten
      let some (_, tag, _) := entries.find? fun e => e.1 == title && e.2.2
        | throw (IO.userError s!"\"{title}\" cannot be chosen in {entries}")
      give [record [17, tag, number.toUInt32, (number >>> 32).toUInt32]]
    | .tap code text flags => keys [keyRecord 14 code text flags, keyRecord 15 code text flags]
    | .hold code text => keys (keyRecord 14 code text :: .replicate 3 (keyRecord 14 code text 0 1))
    | .answer status path =>
      check "a panel is open to be answered" d.panel.isSome
      desk.set { d with answer := some (status, path) }
    | .look what ok => check what (ok d)
    | .move scale =>
      let some (w, h, _) := d.windows.back? | throw (IO.userError "no window")
      let bytes := geometry w.toUInt32 h.toUInt32
      give [bytes.extract 0 32 ++ (record [64 * scale]).extract 0 4 ++ bytes.extract 36 128]
  let kit : GUI.Main.AppKit := {
    now := return (← desk.get).now
    openWindow := fun w h title => do
      check "one window at a time" (!(← desk.get).opened)
      desk.modify fun d => { d with
        opened := true, windows := d.windows.push (w.toNat, h.toNat, title), pictures := 0, times := #[]
        menus := #[], records := [geometry w h, record [2], record [5]] }
    closeWindow := do
      let d ← desk.get
      check "an open window is closed" d.opened
      check "the panel is gone before its window" d.panel.isNone
      desk.set { d with opened := false, records := [] }
    next := fun ms => do
      -- The user acts at any time, also while a picture is due, but not in a window without one.
      let d ← desk.get
      if d.records.isEmpty && d.pictures > 0 then
        let go ← match ← waiting.get with
          | none => pure true
          | some (pictures, stop) => pure (pictures == 0 || d.now ≥ stop)
        if go then
          waiting.set none
          match ← todo.get with
          | step :: rest => todo.set rest; act step
          | [] => give [record [4]]
      let d ← desk.get
      match d.records with
      | first :: rest => desk.set { d with records := rest }; return some first
      | [] =>
        desk.set { d with now := d.now + min (ms.toNat * 1000000) Pace.period + if ms == 0 then 0 else late }
        return none
    present := fun width _ _ => do
      desk.modify fun d => { d with
        pictures := d.pictures + 1, now := d.now + cost, times := d.times.push d.now, drawn := width.toNat }
      waiting.modify (·.map fun (pictures, stop) => (pictures - 1, stop))
    readback := fun _ _ _ => throw (IO.userError "nothing is read back")
    service := fun number rows => do
      check "only menus are asked for" (number != 0)
      desk.modify fun d => { d with menus := d.menus.push (number, rows) }
    transfer := fun op serial _ data _ => do
      let d ← desk.get
      match op with
      | 3 =>
        check "one panel at a time" d.panel.isNone
        let title ← get "title" (match String.fromUTF8? data with
          | some title => .ok title
          | none => .error "not UTF-8")
        desk.set { d with panel := some serial, panels := d.panels.push title, answer := none }
        return .empty
      | 6 =>
        check "the open panel is asked" (d.panel == some serial)
        let some (status, path) := d.answer | return .empty
        desk.set { d with panel := none, answer := none }
        let header := record [0x314e504c, 1, status, path.utf8ByteSize.toUInt32, serial.toUInt32]
        return header.extract 0 32 ++ path.toUTF8
      | 7 =>
        check "the open panel is taken away" (d.panel == some serial)
        desk.set { d with panel := none, revoked := d.revoked + 1 }
        return .empty
      | _ => throw (IO.userError s!"transfer {op}")
    publish := fun _ _ => throw (IO.userError "no accessibility is asked for") }
  let p := GUI.Main.program { backend := .mac, version := "1.2.3", game }
  let effect : GUI.Main.Fx → IO (Option Files.Reply) := fun
    | .app fx => do
      if let .files (.read grant) := fx then files.modify (· ++ [grant.source.path])
      GUI.Main.perform GUI.Sound.silent fx
    | .openLink _ => throw (IO.userError "a link is opened")
  let stats ← if keep then GUI.Mac.runOnMac kit p effect else
    GUI.Main.runMac kit (GUI.Mac.program p) (GUI.Main.windowKey ·.main.app) GUI.Mac.moved
      (GUI.Main.still ·.main.app) GUI.App.host effect GUI.Mac.services
  check "every step was taken" (← todo.get).isEmpty
  let desk ← desk.get
  check s!"the user ended the program, found {repr stats}" (stats.code == 0 && !desk.opened)
  return { desk, stats, files := ← files.get }

/-- Write the test game in a folder of its own, and one that is no game. -/
def withGames (run : String → String → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let game := (dir / "test.nes").toString
    let bad := (dir / "bad.nes").toString
    IO.FS.writeBinFile game Frames.testProgram
    IO.FS.writeBinFile bad (ByteArray.mk #[1, 2, 3])
    run game bad

/-- The titles of windows. -/
def titles (d : Desk) : List String := (d.windows.map (·.2.2)).toList

/-- The title with the test game. -/
def gameTitle : String := "LeanNES – test"

/-! ## The menu bar -/

/-- Row 10: the native table. Its headings, entries, marks and grey entries follow the status; it has no
shortcut that lean-gtk could act on; and a row's message never depends on the status, which
`GUI.Mac.keepMenu` relies on. -/
def menu : Case where
  name := "mac.menu"
  run := do
    let shown := fun (status : Menus.Status) (covered : Bool) =>
      (GUI.Mac.menuTable status covered).groups Menus.menuTitle |>.map fun g =>
        (g.title, g.items.map fun i => (i.title, i.enabled))
    let wanted := fun (loaded : Bool) (pause sound : String) (size : Nat) =>
      [("LeanNES", [("About LeanNES", true)]),
       ("File", [("Open Game…   Cmd+O", true)]),
       ("Game", [(pause ++ "Pause   P", loaded), ("Reset   R", loaded), (sound ++ "Sound", true)]),
       ("View", [1, 2, 3, 4].map fun n => ((if n == size then "• " else "") ++ s!"Size {n}×", true)),
       ("Help", [("Keys", true)])]
    let start := shown {} false
    check s!"the menu at the start, found {start}" (start == wanted false "" "✓ " 1)
    let paused := shown { loaded := true, paused := true, sound := false, size := 3 } false
    check s!"the menu of a paused game, found {paused}" (paused == wanted true "✓ " "" 3)
    check "a covered window has only grey entries"
      ((shown { loaded := true } true).all (·.2.all (!·.2)))
    let actions := fun (status : Menus.Status) (covered : Bool) =>
      (GUI.Mac.menuTable status covered).rows.map fun row => match row.item.message with
        | .menus (.choose action) => some action
        | _ => none
    for loaded in [false, true] do
      for paused in [false, true] do
        for sound in [false, true] do
          for size in [1, 2, 3, 4] do
            for covered in [false, true] do
              let status : Menus.Status := { loaded, paused, sound, size }
              check "no shortcut for lean-gtk"
                (GUI.Mac.menuTable status covered).shortcuts.bindings.isEmpty
              check "the same messages in the same places"
                (actions status covered == (Menus.entries .mac {}).map (some ·.action))

/-- Row 10: a choice in the native menu of a running game acts once, on a fast computer and on one that
is late with every picture; the menu follows; a choice from a menu that is out of date does nothing;
and a new window has the menu again, with which the user goes on. -/
def choose : Case where
  name := "mac.choose"
  run := withGames fun game _ => do
    -- Every choice is made after a few pictures, that is with a menu that lean-gtk has replaced.
    let acts : List Act := [
      .wait 3, .look "the game runs" (·.windows.back? == some (256, 240, gameTitle)),
      .choose "Pause   P", .wait 2, .look "it is paused" (·.offers "✓ Pause   P"),
      .choose "✓ Pause   P", .wait 5, .look "it goes on" (·.offers "Pause   P"),
      .choose "✓ Sound", .wait 5, .look "the sound is off" (·.offers "Sound"),
      .look "a menu for each change and no more" (·.menus.size == 4),
      -- "Sound" is off in this one, and was on in the one before.
      .choose "✓ Sound" (back := 1), .wait 5,
      .look "an old menu does nothing" (fun d => d.offers "Sound" && d.menus.size == 4),
      .choose "Size 2×", .wait 3,
      .look "size 2 has a window with its menu"
        (fun d => d.windows.back? == some (512, 480, gameTitle) && d.offers "• Size 2×" &&
          d.offers "Sound" && d.menus.size == 1),
      .choose "Sound", .wait 3, .look "which works" (·.offers "✓ Sound"),
      .choose "Keys", .wait 3, .look "a sheet greys the menu" (·.grey "Reset   R"),
      .tap 53, .wait 3, .look "until it is closed" (·.offers "Reset   R")]
    for cost in [0, 5000000, 40000000] do
      let ran ← play (some game) acts cost
      check s!"three windows at {cost}, found {ran.desk.windows}" (ran.desk.windows.size == 3)
      check "no panel" ran.desk.panels.isEmpty

/-! ## The shortcuts -/

/-- Rows 5, 7 and 10: a shortcut acts once, a held one too, although the native menu shows it as well;
Cmd+O opens one panel; and behind the panel no key and no entry of the menu acts. -/
def shortcut : Case where
  name := "mac.shortcut"
  run := withGames fun game _ => do
    let ran ← play (some game) [
      .wait 3, .tap 35 "p", .wait 3, .look "P pauses once" (·.offers "✓ Pause   P"),
      .hold 35 "p", .wait 3, .look "a held P goes on once" (·.offers "Pause   P"),
      .tap 35 "p" command, .wait 3, .look "Cmd+P does nothing" (·.offers "Pause   P"),
      openKey, .wait 3, .look "Cmd+O opens a panel" (·.panel.isSome),
      .look "the menu is grey" (fun d => d.entries.all (!·.2.2)),
      openKey, .wait 3, .answer 3, .wait 3,
      .look "the menu is back" (·.offers "Pause   P")]
    check s!"one panel, found {ran.desk.panels}" (ran.desk.panels == #[GUI.Mac.panelTitle])
    check s!"nothing else happened, found {titles ran.desk}" (titles ran.desk == ["LeanNES", gameTitle])
    -- What the made-up panel keeps from the window, `update` drops as well.
    let p := GUI.Main.program { backend := .mac, version := "1.2.3" }
    let event : KeyEvent := { physical := 7, logical := .character 'x', down := true }
    for msg in [App.Msg.key false event, .menus (.choose (.size 2)), .menus (.choose .openGame)] do
      let (m, cmds) := GUI.Mac.update p msg { main := p.init.1, panel := true }
      check "a message from the user is dropped behind the panel"
        (m.panel && cmds.isEmpty && m.main.app.shell.size == 1 && !m.main.app.choosing &&
          m.main.app.shell.pad.pressed == 0)

/-! ## The panel -/

/-- Row 7: Cmd+O and the button of the start screen open the native panel. The chosen file is read and
starts; Cancel changes nothing. The menu's entry has no gesture for lean-gtk, so it opens the chooser in
the window. -/
def panel : Case where
  name := "mac.panel"
  run := withGames fun game _ => do
    let ran ← play none [
      .wait 1, openKey, .wait 3, .answer 3, .wait 3,
      .look "after Cancel the start screen is there"
        (fun d => titles d == ["LeanNES"] && d.panel.isNone && d.offers "Open Game…   Cmd+O"),
      -- Tab goes to the button, Enter presses it.
      .tap 48, .tap 36, .wait 3, .look "the button opens a panel" (·.panel.isSome),
      .answer 2 game, .wait 5, .look "the game runs" (·.windows.back? == some (256, 240, gameTitle))]
    check s!"two panels, found {ran.desk.panels}" (ran.desk.panels.size == 2)
    check s!"the file is read once, found {ran.files}" (ran.files == [game])
    let ran ← play (some game) [
      .wait 3, .choose "Open Game…   Cmd+O", .wait 3,
      .look "the chooser is in a window of size 2"
        (fun d => d.windows.back? == some (512, 480, gameTitle) && d.grey "Open Game…   Cmd+O"),
      .tap 53, .wait 3, .look "Escape closes it" (·.windows.back? == some (256, 240, gameTitle))]
    check "without a panel" ran.desk.panels.isEmpty

/-- Rows 7 and 8: a file that is no game, one that is gone, a panel that fails, a path that lean-gtk
refuses, and a window that is closed while the panel is open. -/
def refused : Case where
  name := "mac.refused"
  run := withGames fun game bad => do
    for path in [bad, bad ++ ".none"] do
      let ran ← play (some game) [
        .wait 3, openKey, .wait 3, .answer 2 path, .wait 3,
        .look "the box greys the menu" (·.grey "Pause   P"),
        .tap 53, .wait 3, .look "Escape closes it" (·.offers "Pause   P")]
      check s!"the game stays, found {titles ran.desk}" (titles ran.desk == ["LeanNES", gameTitle])
      check "the file is read once" (ran.files == [game, path])
    for (status, path) in [((4 : UInt32), ""), (2, "/tmp/a\nb.nes"), (2, "/tmp/a\\b.nes")] do
      let ran ← play (some game) [
        .wait 3, openKey, .wait 3, .answer status path, .wait 3,
        .look "the chooser takes over" (·.windows.back? == some (512, 480, gameTitle))]
      check "nothing is read" (ran.files == [game])
    let ran ← play (some game) [.wait 3, openKey, .wait 3]
    check "the panel goes with its window" (ran.desk.revoked == 1 && ran.desk.windows.size == 2)

/-! ## The clock and the pixels -/

/-- Row 2: a picture for every frame of the game, 60.0988 in a second, although each takes 12 ms and every
wait ends 1.3 ms late. Without `GUI.Main.paced` the delays add up; that shows that the test can see it. -/
def pace : Case where
  name := "mac.pace"
  run := withGames fun game _ => do
    let shown := 50
    for paced in [true, false] do
      let ran ← play (some game) [.wait 25, .wait 30] 12000000 paced 1300000
      let times := ran.desk.times
      check s!"enough pictures, found {times.size}" (times.size > shown)
      let took := times.back! - times[times.size - 1 - shown]!
      let exact := shown * Pace.period
      if paced then
        check s!"{shown} pictures in {took} ns" (took + 1500000 ≥ exact && took ≤ exact + 1500000)
      else check s!"late without the clock: {took} ns" (took > exact + shown * 1300000)

/-- Row 1: on a Retina screen the start screen and a paused game are drawn with the screen's own pixels, a
running game with one a point; the window can go to another screen and back; and the first size is the
largest that fits. -/
def sharp : Case where
  name := "mac.sharp"
  run := withGames fun game _ => do
    discard <| play none [
      .wait 1, .look "the start screen" (·.drawn == 512), .move 1, .wait 1,
      .look "on another screen" (·.drawn == 256), .move 2, .wait 1, .look "and back" (·.drawn == 512)]
    discard <| play (some game) [
      .wait 3, .look "a running game" (fun d => d.drawn == 256 && titles d == ["LeanNES", gameTitle]),
      .tap 35 "p", .wait 3, .look "a paused one" (fun d => d.drawn == 512 && d.offers "✓ Pause   P"),
      .move 1, .wait 1, .look "on another screen" (·.drawn == 256),
      .move 2, .wait 1, .look "and back" (·.drawn == 512),
      .choose "✓ Pause   P", .wait 5, .look "it goes on" (fun d => d.drawn == 256 && d.offers "Pause   P"),
      .move 1, .wait 3, .tap 35 "p", .wait 3, .look "paused there" (·.drawn == 256)]
    let size := fun (usable : Nat) => GUI.Shell.startingSize (GUI.Mac.screenHeight usable)
    let found := [0, 479, 480, 719, 720, 977, 5000].map size
    check s!"the first size, found {found}" (found == [1, 1, 2, 2, 3, 3, 3])

/-! ## One owner of the session -/

/-- Where the console's memory and picture are. -/
@[noinline] private unsafe def placesOf (m : @& GUI.Mac.Model) : IO (USize × USize × Nat) :=
  match m.main.app.shell.game with
  | none => throw (IO.userError "no game in the model")
  | some game =>
    let nes := game.session.nes
    return (ptrAddrUnsafe nes.ram, ptrAddrUnsafe nes.ppu.frame, nes.clkCpu.toNat)

@[implemented_by placesOf]
private opaque places (m : @& GUI.Mac.Model) : IO (USize × USize × Nat)

/-- D-e: through `GUI.Mac.update` the session has one owner: over 30 frames, with a panel opened and
cancelled between them and the menu made for each, the console's buffers stay where they are. A model
that is kept by somebody else shows that the test can see a copy. -/
def ownership : Case where
  name := "mac.ownership"
  run := do
    let p := GUI.Mac.program (GUI.Main.program { backend := .mac, version := "1.2.3" })
    let source : Files.Source := .given "/games/test.nes"
    let frame := fun (k : Nat) => App.Msg.shell (.frame ⟨k * Pace.period, Pace.period⟩)
    let mut m := (p.update (.files (.load source)) p.init.1).1
    m := (p.update (.files (.reply (.read ⟨0, source⟩ (.ok Frames.testProgram)))) m).1
    for k in [1, 2, 3] do m := (p.update (frame k) m).1
    let key : KeyEvent :=
      { physical := 31, logical := .character 'o', down := true, modifiers := { «meta» := true } }
    let some token := (Activation.State.initial.observe { raw := .key key }).2
      | throw (IO.userError "no token")
    let before ← places m
    for k in [4:34] do
      m := (p.update (frame k) m).1
      if k == 10 then
        m := (p.update (.key false key) m).1
        let (next, cmds) := p.update (.start (.gesture { raw := .key key } token)) m
        m := next
        check "the panel opens" (m.panel && cmds matches [.openDialog _ ⟨_, .openFile, _⟩])
      if k == 20 then m := (p.update (GUI.Mac.panelDone (.cancelled ⟨0, .openFile, ""⟩)) m).1
      let table := GUI.Mac.menuTable m.main.app.status (m.main.app.covered || m.panel)
      check "a menu" (table.rows.length == 10)
    let after ← places m
    check "the game ran" (after.2.2 > before.2.2 + 30 * 29000)
    check "no buffer moved" (after.1 == before.1 && after.2.1 == before.2.1)
    let kept := m
    let next ← places (p.update (frame 34) kept).1
    let old ← places kept
    check "those of a shared session do" (next.1 != old.1 || next.2.1 != old.2.1)

end GUITest.Mac
