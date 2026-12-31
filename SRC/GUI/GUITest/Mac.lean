import GUI.Mac
import GUITest.Main

/-!
# Tests of `GUI.Mac`: the native menu bar, and the system's open panel

`play` runs `GUI.Mac.runOnMac`, lean-gtk's AppKit loop included, with a made-up AppKit and a user who
follows a list of steps. The made-up AppKit keeps the rules of lean-gtk's `lgtk_appkit.m` that matter
here: a menu goes with its window, a choice carries the number of the menu it was made in, a grey entry
cannot be chosen, and the window gets no keys while a panel is open. The panel is a made-up `Dialog`. No Mac is needed,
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
  /-- The titles and bounds that windows were given while they were open. -/
  settings : Array Mac.Loop.Settings := #[]
  /-- The menus that the open window was given, with their numbers. -/
  menus : Array (UInt64 × Mac.Service.Rows) := #[]
  /-- The number of the open panel. -/
  panel : Option Nat := none
  /-- The folders of all panels so far. -/
  panels : Array String := #[]
  /-- What the user did with the latest panel. -/
  answer : Files.Answer := .open
  /-- The file that was dropped last. -/
  dropped : String := ""
  /-- The answers whether the place under a dragged file takes it. -/
  takes : Array Bool := #[]
  /-- Panels that went with their window. -/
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
  /-- End the panel. -/
  | answer (what : Files.Answer)
  /-- Choose About in the application menu, which lean-gtk makes. -/
  | about
  /-- Drop a file on the window. -/
  | drop (path : String)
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
the app `cost` nanoseconds, and every wait ends `late` nanoseconds late. -/
def play (game : Option String) (acts : List Act) (cost : Nat := 0) (late : Nat := 0) : IO Ran := do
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
    | .answer what =>
      check "a panel is open to be answered" d.panel.isSome
      desk.set { d with answer := what, panel := none }
    | .about => give [record [23]]
    | .drop path =>
      let place : Point := ⟨.ofPx 20, .ofPx 20⟩
      desk.set { d with dropped := path }
      give [(Mac.Files.Notice.over place).record, (Mac.Files.Notice.dropped 1 place).record]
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
      desk.set { d with
        opened := false, records := [], panel := none, revoked := d.revoked + d.panel.isSome.toNat
        answer := if d.panel.isSome then .cancelled else d.answer }
    configure := fun settings => do
      let d ← desk.get
      check "an open window is configured" d.opened
      desk.set { d with settings := d.settings.push settings }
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
    dragAnswer := some fun takes => desk.modify fun d => { d with takes := d.takes.push takes }
    -- The names of dropped files, in the layout of lean-gtk's `Mac.Files`.
    transfer := fun op serial _ _ _ => do
      check "only names of files are asked for" (op == 8 && serial == 1)
      let path := (← desk.get).dropped
      -- In a URI there is a "/" before the letter of a drive.
      let names := s!"file://{if path.startsWith "/" then "" else "/"}{path}\n".toUTF8
      let word := fun (n : Nat) => (record [n.toUInt32]).extract 0 4
      return "LPF1".toUTF8 ++ word 1 ++ word 2 ++ word names.size ++ word 1 ++ word 0 ++ word 0 ++ word 0 ++ names
    publish := fun _ _ => throw (IO.userError "no accessibility is asked for") }
  let dialog : Dialog := {
    ask := fun number folder => do
      check "one panel at a time" (← desk.get).panel.isNone
      desk.modify fun d => { d with panel := some number, panels := d.panels.push folder, answer := .open }
    look := fun _ => return (← desk.get).answer
    close := pure () }
  let p := GUI.Main.program { backend := .mac, version := "1.2.3", game, systemDialog := true }
  let effect : GUI.Main.Fx → IO (Option Files.Reply) := fun
    | .app fx => do
      if let .files (.read grant) := fx then files.modify (· ++ [grant.source.path])
      GUI.Main.perform GUI.Sound.silent dialog fx
    | .openLink _ => throw (IO.userError "a link is opened")
  let stats ← GUI.Mac.runOnMac kit p effect
  check "every step was taken" (← todo.get).isEmpty
  let desk ← desk.get
  check s!"the user ended the program, found {repr stats}" (stats.code == 0 && !desk.opened)
  return { desk, stats, files := ← files.get }

/-- Write the test game in a folder of its own, and one that is no game. -/
def withGames (run : String → String → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    -- With "/" also on Windows, as in the names of dropped files.
    let folder := dir.toString.map fun c => if c == '\\' then '/' else c
    let game := folder ++ "/test.nes"
    let bad := folder ++ "/bad.nes"
    IO.FS.writeBinFile game Frames.movingProgram
    IO.FS.writeBinFile bad (ByteArray.mk #[1, 2, 3])
    run game bad

/-- The titles of windows. -/
def titles (d : Desk) : List String := (d.windows.map (·.2.2)).toList

/-- The title with the test game. -/
def gameTitle : String := "LeanNES – test"

/-! ## The menu bar -/

/-- Row 10: the native table. Its headings, entries, marks and grey entries follow the status; it has no
shortcut that lean-gtk could act on; and a row's message never depends on the status. -/
def menu : Case where
  name := "mac.menu"
  run := do
    let shown := fun (status : Menus.Status) (covered : Bool) =>
      (GUI.Mac.menuTable status covered).groups Menus.menuTitle |>.map fun g =>
        (g.title, g.items.map fun i => (i.title, i.enabled))
    let wanted := fun (loaded : Bool) (pause sound : String) (size : Nat) =>
      [("File", [("Open Game…   Cmd+O", true)]),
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
      .tap 53, .wait 3, .look "until it is closed" (·.offers "Reset   R"),
      .about, .wait 3, .look "About in the application menu opens the sheet" (·.grey "Reset   R"),
      .tap 53, .wait 3, .look "and goes" (·.offers "Reset   R")]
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
      openKey, .wait 3, .answer .cancelled, .wait 12,
      .look "the menu is back" (·.offers "Pause   P")]
    check s!"one panel, found {ran.desk.panels}" (ran.desk.panels.size == 1)
    check s!"nothing else happened, found {titles ran.desk}" (titles ran.desk == ["LeanNES", gameTitle])

/-! ## The panel -/

/-- Row 7: Cmd+O, the button of the start screen and File > Open Game all open the system's panel, and none
opens the chooser in the window. The chosen file is read and starts; Cancel changes nothing; the next panel
opens in the folder of the last file. -/
def panel : Case where
  name := "mac.panel"
  run := withGames fun game _ => do
    let ran ← play none [
      .wait 1, openKey, .wait 3, .answer .cancelled, .wait 3,
      .look "after Cancel the start screen is there"
        (fun d => titles d == ["LeanNES"] && d.panel.isNone && d.offers "Open Game…   Cmd+O"),
      -- Tab goes to the button, Enter presses it.
      .tap 48, .tap 36, .wait 3, .look "the button opens a panel" (·.panel.isSome),
      .answer (.chosen game), .wait 5,
      .look "the game runs" (·.windows.back? == some (256, 240, gameTitle)),
      .wait 3, .choose "Open Game…   Cmd+O", .wait 12,
      .look "the menu opens a panel over the running game"
        (fun d => d.panel.isSome && d.grey "Open Game…   Cmd+O" && d.windows.size == 2),
      .answer (.chosen game), .wait 12, .look "it is done" (·.offers "Open Game…   Cmd+O")]
    check s!"the panels' folders, found {ran.desk.panels}"
      (ran.desk.panels == #["/", "/", Files.folderOf game])
    check s!"the file is read twice, found {ran.files}" (ran.files == [game, game])

/-- Rows 7 and 8: a file that is no game, one that is gone, a system without a panel, and a window that is
closed while the panel is open. -/
def refused : Case where
  name := "mac.refused"
  run := withGames fun game bad => do
    for path in [bad, bad ++ ".none", "/tmp/a\nb.nes"] do
      let ran ← play (some game) [
        .wait 3, openKey, .wait 3, .answer (.chosen path), .wait 12,
        .look "the box greys the menu" (·.grey "Pause   P"),
        .tap 53, .wait 3, .look "Escape closes it" (·.offers "Pause   P")]
      check s!"the game stays, found {titles ran.desk}" (titles ran.desk == ["LeanNES", gameTitle])
      check "the file is read once" (ran.files == [game, path])
    let ran ← play (some game) [
      .wait 3, openKey, .wait 3, .answer .unavailable, .wait 12,
      .look "the chooser takes over" (·.windows.back? == some (512, 480, gameTitle))]
    check "nothing is read" (ran.files == [game])
    let ran ← play (some game) [.wait 3, openKey, .wait 3]
    check "the panel goes with its window" (ran.desk.revoked == 1 && ran.desk.windows.size == 2)

/-- Row 7: a game that is dropped on the window starts, on the start screen and in place of another game. -/
def drop : Case where
  name := "mac.drop"
  run := withGames fun game bad => do
    let ran ← play none [
      .wait 1, .drop game, .wait 5, .look "the game runs" (·.windows.back? == some (256, 240, gameTitle)),
      .drop bad, .wait 12, .look "a file that is no game brings the box" (·.grey "Pause   P")]
    check s!"both are read, found {ran.files}" (ran.files == [game, bad])
    check s!"the window takes files, found {ran.desk.takes}" (ran.desk.takes == #[true, true])
    check "nothing was refused" (ran.stats.refused == 0)

/-- The title and the bounds that lean-gtk gives an open window are those it was opened with. -/
def configured : Case where
  name := "mac.configured"
  run := withGames fun game _ => do
    let ran ← play (some game) [.wait 3, .choose "Size 2×", .wait 3, .tap 35 "p", .wait 3]
    let found := ran.desk.settings.map fun s => (s.title, s.least, s.most)
    check s!"titles and bounds, found {repr found}" (found.all fun (title, least, most) =>
      (titles ran.desk).contains title && least == most && (least == (256, 240) || least == (512, 480)))

/-! ## The clock and the pixels -/

/-- Row 2: a picture for every frame of the game, 60.0988 in a second, although each takes 12 ms and every
wait ends 1.3 ms late: lean-gtk keeps the frame messages on multiples of `Pace.period`. This AppKit has no
surfaces, so `present` shows the pictures. -/
def pace : Case where
  name := "mac.pace"
  run := withGames fun game _ => do
    let mut session ← get "game" (Play.load Frames.movingProgram)
    for _ in [0:10] do session := Play.frame session 0
    for k in [0:60] do
      let before := session.rgb
      session := Play.frame session 0
      check s!"the test game changes its picture in every frame, not in {k}" (session.rgb != before)
    let shown := 50
    let ran ← play (some game) [.wait 25, .wait 30] 12000000 1300000
    let times := ran.desk.times
    check s!"enough pictures, found {times.size}" (times.size > shown)
    let took := times.back! - times[times.size - 1 - shown]!
    let exact := shown * Pace.period
    check s!"{shown} pictures in {took} ns" (took + 2500000 ≥ exact && took ≤ exact + 2500000)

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
@[noinline] private unsafe def placesOf (m : @& GUI.Main.Model) : IO (USize × USize × Nat) :=
  match m.app.shell.game with
  | none => throw (IO.userError "no game in the model")
  | some game =>
    let nes := game.session.nes
    return (ptrAddrUnsafe nes.ram, ptrAddrUnsafe nes.ppu.frame, nes.clkCpu.toNat)

@[implemented_by placesOf]
private opaque places (m : @& GUI.Main.Model) : IO (USize × USize × Nat)

/-- D-e: through `GUI.Main.update` the session has one owner: over 30 frames, with a panel opened and
cancelled between them and the menu made for each, the console's buffers stay where they are. A model
that is kept by somebody else shows that the test can see a copy. -/
def ownership : Case where
  name := "mac.ownership"
  run := do
    let p := GUI.Main.program { backend := .mac, version := "1.2.3", systemDialog := true }
    let source : Files.Source := .given "/games/test.nes"
    let frame := fun (k : Nat) => App.Msg.shell (.frame ⟨k * Pace.period, Pace.period⟩)
    let mut m := (p.update (.files (.load source)) p.init.1).1
    m := (p.update (.files (.reply (.read ⟨0, source⟩ (.ok Frames.testProgram)))) m).1
    -- The window with the game's title is on the screen; until then effects are kept back.
    m := (p.update (.shell (.window .mapped)) m).1
    for k in [1, 2, 3] do m := (p.update (frame k) m).1
    let before ← places m
    for k in [4:34] do
      m := (p.update (frame k) m).1
      if k == 10 then
        let (next, cmds) := p.update (.menus (.choose .openGame)) m
        m := next
        check "the panel opens" (m.app.asking && cmds matches [.app (.app (.files (.ask 1 _)))])
      if k == 20 then
        m := (p.update (.files (.reply (.asked 1 .cancelled))) m).1
        check "and closes" !m.app.asking
      let table := GUI.Mac.menuTable m.app.status (m.app.covered || m.app.asking)
      check "a menu" (table.rows.length == 9)
    let after ← places m
    check "the game ran" (after.2.2 > before.2.2 + 30 * 29000)
    check "no buffer moved" (after.1 == before.1 && after.2.1 == before.2.1)
    let kept := m
    let next ← places (p.update (frame 34) kept).1
    let old ← places kept
    check "those of a shared session do" (next.1 != old.1 || next.2.1 != old.2.1)

end GUITest.Mac
