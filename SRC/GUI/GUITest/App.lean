import GUI.App
import GUITest.Kit
import GUITest.Pace
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.App`: the whole window

The app's own program runs on lean-gtk's headless runtime with the app's own host configuration.
Around it stand a made-up display, which gives the window the size it asks for, and a pure fake
effect handler, which answers from a made-up file system and keeps the sound. Keys, clicks and
drops go in as the native events a display would send. `Frames` and `Golden` use the same frame.
-/

namespace GUITest.App

open LeanGtk GUI GUI.App

/-! ## The made-up surroundings -/

/-- A file that is no game. -/
def noGame : ByteArray := "This is not a game.".toUTF8

/-- The folders of the made-up file system. -/
def folder : String → Option (Array FileChooser.Entry)
  | "/games" => some #[⟨"readme.txt", .file⟩, ⟨"test.nes", .file⟩, ⟨"bad.nes", .file⟩]
  | _ => none

/-- Its files. -/
def file : String → Except String ByteArray
  | "/games/test.nes" | "/tmp/a b.nes" => .ok Pace.game
  | "/games/bad.nes" => .ok noGame
  | _ => .error "no such file"

/-- The settings of the tests: size 1, and the chooser starts in /games. -/
def settings : Settings := { folder := "/games", version := "1.2.3" }

/-- The app on the headless runtime. -/
abbrev Machine := Headless.Machine Model Msg Fx .default

/-- The app and what the surroundings have seen of it. -/
structure Running where
  machine : Machine
  /-- Every effect carried out, in order. -/
  effects : List Fx := []
  /-- Every file the app asked for is found here. -/
  files : String → Except String ByteArray := file

/-- The driver's fonts. -/
def fonts : IO (LayoutFonts .default) :=
  get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)

/-- The runtime's configuration for a window as large as `m` asks for. -/
def config (m : Model) : IO (Runtime.Config Msg .default) := do
  let size := windowSize m
  return {
    context := { fonts := (← fonts), constraints := .tight size }
    target := { w := size.w.toRat.floor.toNat, h := size.h.toRat.floor.toNat }
    host := host }

/-- The answer of the fake effect handler, as the table in `GUI.App` says. -/
def answer (files : String → Except String ByteArray) (id : EffectId) :
    Fx → HostInput Msg Files.Reply
  | .shell _ => .acknowledge id
  | .files (.list ticket) => .effectDone id (.listed ticket (folder ticket.directory))
  | .files (.read grant) => .effectDone id (.read grant (files grant.source.path))
  | .files (.ask ..) => .acknowledge id
  | .files (.look number) => .effectDone id (.asked number .unavailable)

mutual

/-- Look at what the last input led to: fail on an error of the runtime, carry out the effects, and
give the window the size it asks for. -/
partial def settle (r : Running) : IO Running := do
  let mut r := r
  let steps := r.machine.steps
  for step in steps do
    if let some e := step.output.errors.head? then throw (IO.userError s!"runtime error: {e}")
    for (id, fx) in step.output.effects do
      r ← send { r with effects := r.effects ++ [fx] } (answer r.files id fx)
  let wanted := windowSize r.machine.state.model
  if r.machine.state.cfg.context.constraints != .tight wanted then
    r ← send r (.native (.window (.resized wanted)))
  return r

/-- Send one input and everything that follows from it. -/
partial def send (r : Running) (input : HostInput Msg Files.Reply) : IO Running := do
  settle { r with machine := ← get "input" (Headless.send (program settings) r.machine input) }

end

/-- Start the app. -/
def launch (s : Settings := settings) (files : String → Except String ByteArray := file) :
    IO Running := do
  settle { machine := ← get "start" (Headless.start (program s) (← config (init s).1)), files }

/-- The state of the app. -/
def Running.model (r : Running) : Model := r.machine.state.model

/-- Send native events, one after another. -/
def events (r : Running) (list : List RawEvent) : IO Running :=
  list.foldlM (fun r e => send r (.native e)) r

/-- Give the app a message, as the system does with `openPath` or a native menu bar. -/
def tell (r : Running) (msg : Msg) : IO Running := send r (.retry [{ message := msg }])

/-- The event of a key going down or up. Keys of the pad get their place on X11. -/
def keyEvent (logical : LogicalKey) (down : Bool) (modifiers : Modifiers := {}) : RawEvent :=
  let physical : UInt32 := match logical with
    | .enter => 36 | .tab => 23 | .up => 111 | .down => 116 | .left => 113 | .right => 114
    | _ => 200
  .key { physical, logical, down, modifiers }

/-- Press and release a key. -/
def tap (r : Running) (logical : LogicalKey) (modifiers : Modifiers := {}) : IO Running :=
  events r [keyEvent logical true modifiers, keyEvent logical false modifiers]

/-- The time of game frame `n`. lean-gtk gives no frame message at time 0, so frame 0, which only
sets the starting point of the game's clock, comes one period later. -/
def at_ (n : Nat) : Instant := (n + 1) * Pace.period

/-- Let the clock run through the game frames `first` to `last`, one reading for each. -/
def play (r : Running) (first last : Nat) : IO Running :=
  (List.range' first (last + 1 - first)).foldlM (fun r n => send r (.clock (at_ n))) r

/-- A node and all nodes under it. -/
partial def nodes (t : LaidOut Msg .default) : List (LaidOut Msg .default) :=
  t :: t.children.toList.flatMap nodes

/-- Every node of the window on the screen. -/
def presented (r : Running) : IO (List (LaidOut Msg .default)) := do
  let some root := r.machine.state.host.route.root | throw (IO.userError "nothing is presented")
  return nodes root

/-- What a node shows or is called. -/
def words (t : LaidOut Msg .default) : String :=
  t.source.props.accessibilityLabel.getD (t.source.props.text ++ t.source.props.label)

/-- Whether a text is on the screen; a line break counts as a space. -/
def shows (r : Running) (text : String) : IO Bool := do
  return (← presented r).any fun t => (words t).replace "\n" " " == text

/-- Click in the middle of the control with this name. -/
def click (r : Running) (name : String) : IO Running := do
  let some t := (← presented r).find? fun t => words t == name && t.source.kind == .button
    | throw (IO.userError s!"no control \"{name}\"")
  let f := t.visibleFrame
  let position : Point := ⟨⟨(f.x0.units + f.x1.units) / 2⟩, ⟨(f.y0.units + f.y1.units) / 2⟩⟩
  events r [.pointer { action := .enter, position }, .pointer { action := .down 1, position },
    .pointer { action := .up 1, position }]

/-- Press Tab until the control with this name has the keyboard focus. -/
def tabTo (r : Running) (name : String) : IO Running := do
  let mut r := r
  for _ in [0:20] do
    let focused := (r.machine.state.accessibility.map (·.entries)).getD [] |>.any fun e =>
      e.name == name && e.focused
    if focused then return r
    r ← events r [keyEvent .tab true]
  throw (IO.userError s!"Tab does not reach the control \"{name}\"")

/-- The game, or fail the test. -/
def gameOf (r : Running) : IO Shell.Game := do
  let some game := r.model.shell.game | throw (IO.userError "no game in the model")
  return game

/-- What tells two sessions apart: CPU cycles, work RAM, picture and sound. -/
def seen (s : Play.Session) : UInt64 × List UInt8 × ByteArray × ByteArray :=
  (s.nes.clkCpu, s.nes.ram.toList, s.rgb, s.ds.out)

/-- Opaque RGBA of packed RGB24. -/
def opaqueRgba (rgb : ByteArray) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (rgb.size / 3 * 4)
  for i in [:rgb.size / 3] do
    bytes := (((bytes.push rgb[3 * i]!).push rgb[3 * i + 1]!).push rgb[3 * i + 2]!).push 255
  return bytes

/-- The picture's place in a window of size 1: the rows below the menu bar. -/
def belowBar (s : Surface) : ByteArray :=
  s.bytes.extract (4 * Shell.width * Menus.barHeight .x11) s.bytes.size

/-- The test game after these frames, by hand. -/
def byHand (keys : List UInt32) : IO Play.Session := do
  return keys.foldl Play.frame (← get "game" (Play.load Pace.game))

/-- The app with the test game running, after its clock's starting point, frame 0. -/
def playing : IO Running := do
  let r ← launch { settings with game := some "/games/test.nes" }
  check "the game is loaded" r.model.shell.loaded
  play r 0 0

/-- Check the window: its title, and its size with the menu bar on the surface. -/
def checkWindow (r : Running) (title : String) (n : Nat) : IO Unit := do
  let s ← get "surface" r.machine.surface
  check s!"the title {title}, found {r.machine.state.title}" (r.machine.state.title == title)
  check s!"size {n} with the menu bar, found {s.w} by {s.h}" (s.w == 256 * n && s.h == 240 * n + 24)

/-! ## The tests -/

/-- Rows 1, 5, 6, 7, 9, 10 and 11 in one go, as a user does it: the start screen, the chooser and
a file in it by keyboard, playing, pause, another size and About by the menus, quit. -/
def endToEnd : Case where
  name := "app.endToEnd"
  run := do
    let r ← launch
    checkWindow r "LeanNES" 1
    check "the start screen" (← shows r Start.freeGamesLine)
    let r ← tap (← tabTo r Start.openLabel) .enter
    check "the chooser is open, at size 2" (r.model.choosing && !r.model.menus.opened.isSome)
    checkWindow r "LeanNES" 2
    let r ← tap (← tabTo r "test.nes") .enter
    let r ← tap (← tabTo r "Open") .enter
    let asked := r.effects.filterMap fun
      | .files (.list ticket) => some ("list " ++ ticket.directory)
      | .files (.read grant) => some ("read " ++ grant.source.path)
      | _ => none
    check s!"one folder is listed and one file read, found {asked}"
      (asked == ["list /games", "read /games/test.nes"])
    check "the game is loaded, the chooser closed" (r.model.shell.loaded && !r.model.covered)
    checkWindow r "LeanNES – test" 1
    check "Enter for \"Open\" is not Start for the game" (r.model.shell.pad.pressed == 0)
    let r ← play { r with effects := [] } 0 5
    check "five frames are played" (seen (← gameOf r).session == seen (← byHand (.replicate 5 0)))
    check "with their sound" (r.effects.length == 5)
    check "the picture is below the menu bar"
      (belowBar (← get "surface" r.machine.surface) == opaqueRgba (← gameOf r).session.rgb)
    let r ← play (← tap r (.character 'p')) 6 8
    check "P pauses: \"Paused\" is shown and nothing runs"
      (r.model.shell.paused && (← shows r "Paused") &&
        seen (← gameOf r).session == seen (← byHand (.replicate 5 0)))
    let r ← click (← click r "Help") "About LeanNES"
    check "About is open, the menu closed"
      ((← shows r (Start.aboutHeading "1.2.3")) && r.model.menus.opened.isNone)
    let r ← click r Start.closeLabel
    check "About is closed" (!(← shows r (Start.aboutHeading "1.2.3")) && !r.model.covered)
    let r ← click r "Game"
    check "the open menu marks Pause and Sound"
      (((← presented r).filter (·.source.props.text == "✓")).length == 2)
    let r ← click (← click r "View") "Size 2×"
    checkWindow r "LeanNES – test" 2
    check "still paused" (← shows r "Paused")
    check "the app runs" (!r.machine.state.closed)
    let r ← tap r (.character 'q') { control := true }
    check "Ctrl+Q quits" r.machine.state.closed
    let closed ← events (← launch) [.window .closeRequested]
    check "and so does closing the window" closed.machine.state.closed

/-- Rows 4, 5 and 10: every key acts once and in one place. P and R reach the game through the
menus' shortcuts only; the pad's keys reach it, also with a menu open; Tab and Enter open no menu. -/
def keys : Case where
  name := "app.keys"
  run := do
    let r ← playing
    let held := fun (r : Running) (key : LogicalKey) => do
      let .key e := keyEvent key true | return r
      events r [.key e, .key { e with «repeat» := true }, .key { e with down := false }]
    for key in ['p', 'P'] do
      let r ← held r (.character key)
      check s!"{key} held pauses once" r.model.shell.paused
      check s!"{key} again goes on" (!(← held r (.character key)).model.shell.paused)
    let r ← held r (.character 'r')
    check "R presses the reset button" ((← gameOf r).reset)
    let r ← play r 1 2
    check "for one frame" (seen (← gameOf r).session == seen (← byHand [0x200, 0]))
    let r ← events r [keyEvent .tab true, keyEvent .enter true]
    check "Tab and Enter are Select and Start" (r.model.shell.pad.pressed == 0x0C)
    check "and open no menu" r.model.menus.opened.isNone
    let r ← events (← click r "Game") [keyEvent (.character 'x') true]
    check "the pad works with a menu open"
      (r.model.menus.opened == some .game && r.model.shell.pad.pressed == 0x0D)
    let r ← tap r .escape
    check "Escape closes the menu and nothing else"
      (r.model.menus.opened.isNone && r.model.shell.pad.pressed == 0x0D)
    let r ← events r [.window (.focus false)]
    check "nothing is held without the keyboard" (r.model.shell.pad.pressed == 0)

/-- Give messages to `update` directly, without a runtime: the last model and all effects. -/
def sendAll (m : Model) (msgs : List Msg) : Model × List Fx :=
  msgs.foldl (init := (m, [])) fun (m, fx) msg =>
    let (m, cmds) := update msg m
    (m, fx ++ cmds.filterMap fun | .app e => some e | _ => none)

/-- The message of a frame of the display at the time of game frame `n`. Not to be mixed with clock
readings: the runtime counts the time of its frame messages from its own first one. -/
def frameAt (n : Nat) : Msg := .shell (.frame ⟨at_ n, Pace.period⟩)

/-- Rows 4, 5, 7, 8, 10 and 11: a sheet, the chooser and the box take the keyboard. The pad is
released when they open, an open menu closes, and no key reaches the game or the menus. The game
goes on behind them, with its sound, as in the Tcl/Tk app. On the runtime: Tab and Enter work in a
sheet, and the Enter that closes it is not Start. -/
def covered : Case where
  name := "app.covered"
  run := do
    let r ← launch { settings with game := some "/games/test.nes" }
    let key := fun (logical : LogicalKey) => Msg.key false
      { physical := if logical == .up then 111 else 200, logical, down := true }
    let (m, _) := sendAll r.model [frameAt 0, key (.character 'x'), .menus (.show (some .help))]
    check "X is held and a menu is open"
      (m.shell.pad.pressed == 0x01 && m.menus.opened == some .help)
    let grant : Files.Grant := ⟨1, .given "/games/bad.nes"⟩
    let ways : List (String × List Msg) :=
      [("About", [.menus (.choose .about)]), ("Keys", [.menus (.choose .keys)]),
       ("the chooser", [.menus (.choose .openGame)]),
       ("the box", [openPath "/games/bad.nes", .files (.reply (.read grant (.ok noGame)))])]
    for (what, msgs) in ways do
      let (m, _) := sendAll m msgs
      check s!"{what} is open, the menu closed" (m.covered && m.menus.opened.isNone)
      check s!"{what}: the pad is released" (m.shell.pad.pressed == 0)
      let (m, fx) := sendAll m ([.character 'x', .character 'p', .character 'r', .function 1, .up].map key)
      let some game := m.shell.game | throw (IO.userError "no game")
      check s!"{what}: no key reaches the game or the menus"
        (fx.isEmpty && m.shell.pad.pressed == 0 && !m.shell.paused && !game.reset && m.covered)
      let (m, fx) := sendAll m [frameAt 1, frameAt 3]
      let some game := m.shell.game | throw (IO.userError "no game")
      check s!"{what}: the game goes on without keys"
        (seen game.session == seen (← byHand [0, 0, 0]))
      check s!"{what}: with its sound" (fx.length == 2 && fx.all (· matches .shell (.pcm _)))
    let r ← tap r (.function 1)
    let closed ← events (← tabTo r Start.closeLabel) [keyEvent .enter true]
    check "Enter on \"Close\" closes the sheet" (!closed.model.covered)
    check "and is not Start" (closed.model.shell.pad.pressed == 0)
    let closed ← tap r .escape
    check "Escape closes the sheet" (!closed.model.covered)
    let closed ← events closed [keyEvent .enter true]
    check "then Enter is Start again" (closed.model.shell.pad.pressed == 0x08)

/-- Row 8: a refused file leaves the running game as it is, still running; the box covers it; and
"OK" works by click while the game runs behind it. -/
def refused : Case where
  name := "app.refused"
  run := do
    let r ← tell (← play (← playing) 1 3) (openPath "/games/bad.nes")
    check "the box is open" (← shows r "This file cannot be played.")
    checkWindow r "LeanNES – test" 1
    check "the game has not changed" (seen (← gameOf r).session == seen (← byHand [0, 0, 0]))
    let r ← play r 4 4
    check "and runs on" (seen (← gameOf r).session == seen (← byHand (.replicate 4 0)))
    -- lean-gtk counts a click on "OK" only after the pointer has rested there for half a second.
    let some ok := (← presented r).find? (words · == "OK") | throw (IO.userError "no \"OK\"")
    let position : Point := ⟨ok.visibleFrame.x0 + 5, ok.visibleFrame.y0 + 5⟩
    let r ← events r [.pointer { action := .enter, position }, .pointer { action := .move, position }]
    let r ← play r 5 40
    let r ← events r [.pointer { action := .down 1, position }, .pointer { action := .up 1, position }]
    check "\"OK\" closes the box" (!r.model.covered)
    check "the game is still the same" (seen (← gameOf r).session == seen (← byHand (.replicate 40 0)))

/-- Drop files at a point of the window, as the X11 driver does. -/
def drop (r : Running) (addresses : String) (place : Point) : IO Running := do
  let payload ← get "addresses" (FileDrop.decode .default addresses.toUTF8)
  let s := r.machine.state
  let some targets := Route.fileTargets (Host.routing s.cfg.host s.subscriptions) s.host.route
    | throw (IO.userError "the window takes no files")
  let some target := FileDrop.targetAt targets.tree targets.accepts place
    | throw (IO.userError "this place takes no files")
  let some msg := targets.deliver ⟨target, place, payload⟩
    | throw (IO.userError "the drop gives no message")
  tell r msg

/-- Row 7: a file dropped on the start screen, over a game, on the menu bar or on an open sheet
starts, from power on; and so does a file that the system hands over. -/
def opened : Case where
  name := "app.opened"
  run := do
    let start ← launch
    let game ← play (← playing) 1 3
    let sheet ← tap game (.function 1)
    let cases : List (String × Running × Point) :=
      [("the start screen", start, ⟨128, 130⟩), ("a game", game, ⟨128, 130⟩),
       ("the menu bar", game, ⟨20, 10⟩), ("a sheet", sheet, ⟨128, 130⟩)]
    for (place, r, point) in cases do
      let r ← drop r "file:///tmp/a%20b.nes\r\n" point
      check s!"a file dropped on {place} starts" (r.machine.state.title == "LeanNES – a b" &&
        !r.model.covered && seen (← gameOf r).session == seen (← byHand []))
    let r ← tell game (openPath "/tmp/a b.nes")
    check "a file from the system starts" (r.machine.state.title == "LeanNES – a b" &&
      seen (← gameOf r).session == seen (← byHand []))

/-- Whether `inner` lies in `outer`. -/
def inside (inner outer : Rect) : Bool :=
  decide (outer.x0 ≤ inner.x0 ∧ outer.y0 ≤ inner.y0 ∧ inner.x1 ≤ outer.x1 ∧ inner.y1 ≤ outer.y1)

/-- Row 1 and D32: at each size the window is 256·n by 240·n and the menu bar, fixed, and at least
size 2 while the chooser is open; the start screen, both sheets, the box and the chooser fit with
the bar; on macOS there is no bar in the window. -/
def layout : Case where
  name := "app.layout"
  run := do
    let font ← fonts
    for (backend, bar) in [(Pad.Backend.x11, 24), (.mac, 0)] do
      let first := (init { settings with backend }).1
      let after := fun msgs => msgs.foldl (fun m msg => (update msg m).1) first
      let states : List (String × Model × List String) :=
        [("the start screen", first, [Start.title, Start.openLabel, Start.keysLine]),
         ("About", after [.menus (.choose .about)], [Start.closeLabel, Start.projectAddress]),
         ("Keys", after [.menus (.choose .keys)], Start.keysText ++ [Start.closeLabel]),
         ("the box", { first with files.panel := .refused "bad.nes: not a game" }, ["OK"]),
         ("the chooser", after [.files .open], ["Open", "Cancel", "Show all files"])]
      for (what, m, texts) in states do
        for n in Shell.sizes do
          let m := (update (.shell (.size n)) m).1
          let shown := if what == "the chooser" then max 2 n else n
          let size : Size := ⟨.ofPx (256 * shown), .ofPx (240 * shown + bar : Nat)⟩
          let s := scene m
          let _ ← get "a valid window" s.checked
          check s!"{what}, size {n}: the window's size" (windowSize m == size &&
            s.options.initial == some size && s.options.minimum == some size &&
            s.options.maximum == some size)
          let measured ← get "measure" ((build s.content.one).toLayout font (lim := .default))
          let root := (← get "place" (measured.place (.tight size))).root
          check s!"{what}, size {n}: the window is large enough" (!root.box.overflow)
          let window : Rect := .ofOriginSize ⟨0, 0⟩ size
          let bare := fun (s : String) => s.toList.filter (!·.isWhitespace)
          let all := nodes root
          let whole := "".intercalate (all.map fun t => t.source.props.text ++ t.source.props.label)
          for text in texts do
            check s!"{what}, size {n}: \"{text}\" is shown"
              (((String.ofList (bare whole)).splitOn (String.ofList (bare text))).length > 1)
          for t in all do
            let some p := t.paragraph | continue
            if (t.source.props.text ++ t.source.props.label).isEmpty then continue
            let place : Rect := .ofOriginSize t.textOrigin ⟨p.contentWidth, p.size.h⟩
            check s!"{what}, size {n}: \"{words t}\" is inside the window" (inside place window)
          check s!"{what}, size {n}: the menu bar is there or not"
            (all.any (words · == "Menu bar") == (bar != 0))
    let open' := (update (.files .open) (init settings).1).1
    let back := (update (.files .close) open').1
    check "after the chooser the chosen size is back"
      (windowSize back == ⟨256, .ofPx 264⟩ && back.shell.size == 1)

/-- Rows 3 and 10: the menus show the state of the app and change it. Pause and Reset need a game;
without a sound device Sound is off and stays off, and the game runs. -/
def menus : Case where
  name := "app.menus"
  run := do
    let choose := fun (m : Model) (action : Menus.Action) => sendAll m [.menus (.choose action)]
    let first := (init settings).1
    check "at first" (first.status == { size := 1 })
    check "Pause and Reset do nothing without a game"
      ((choose first .togglePause).1.status == first.status && (choose first .reset).2.isEmpty)
    check "Sound can be switched off without a game"
      ((choose first .toggleSound).1.status == { sound := false, size := 1 })
    let m := (← playing).model
    let (m, fx) := choose m .togglePause
    check "Pause is marked, and drops the queued sound"
      (m.status == { loaded := true, paused := true, size := 1 } && fx == [.shell .soundClear])
    check "and again it goes on" (!(choose m .togglePause).1.status.paused)
    let (m, fx) := choose m .toggleSound
    check "Sound off drops the queued sound" (!m.status.sound && fx == [.shell .soundClear])
    check "and on again" (choose m .toggleSound).1.status.sound
    check "Reset presses the button" ((choose m .reset).1.shell.game.any (·.reset))
    check "the size is marked" ((choose m (.size 4)).1.status.size == 4)
    let silent := (← launch { settings with soundDevice := false, game := some "/games/test.nes" }).model
    check "without a device Sound is off" (!silent.status.sound)
    let (silent, _) := choose silent .toggleSound
    check "and stays off" (!silent.status.sound)
    let (silent, _) := sendAll silent [frameAt 0, frameAt 1]
    check "the game runs" (silent.shell.game.map (seen ·.session) == some (seen (← byHand [0])))

/-! ## One owner -/

/-- `address` in compiled code. -/
private unsafe def addressImpl {α : Type} (a : @& α) : USize := ptrAddrUnsafe a

/-- Where a value is in memory. Only for this test: not a function of the value. -/
@[implemented_by addressImpl]
private opaque address {α : Type} (a : @& α) : USize

/-- What is looked at between two inputs: the CPU cycles run so far, and the addresses of the
console's work RAM and of the PPU's frame buffer. `Play.frame` copies a session that has a second
owner, and then both buffers move. -/
private structure Look where
  cycles : UInt64
  ram : USize
  picture : USize

/-- Look at a model. An action, so that the compiler cannot move it past the next input and keep
the model for it, which would itself be a second owner. -/
@[noinline] private def look (m : @& Model) : IO Look := do
  match m.shell.game with
  | none => throw (IO.userError "no game in the model")
  | some game =>
    let nes := game.session.nes
    return { cycles := nes.clkCpu, ram := address nes.ram, picture := address nes.ppu.frame }

/-- Whether the game ran between two looks, and whether a buffer moved. -/
private def compare (a b : Look) : Bool × Bool :=
  (a.cycles != b.cycles, a.ram != b.ram || a.picture != b.picture)

/-- The state of the app on the runtime, to be passed on and never kept. -/
abbrev State := Runtime.State Model Msg .default

/-- What `drive` has seen. -/
structure Count where
  /-- The sound sent out since this was last emptied. -/
  sound : ByteArray := .empty
  errors : List String := []

/-- Hand `event` to the runtime with everything it leads to, answering the effects from `files`.
Unlike `send` this keeps no second reference to the state. -/
partial def drive (p : Program Model Msg Fx Files.Reply) (files : String → Except String ByteArray)
    (state : State) (event : HostInput Msg Files.Reply) (count : Count) : State × Count :=
  let (state, out) := Runtime.step p state event
  follow p files state out count
where
  /-- Go on after a step. -/
  follow (p : Program Model Msg Fx Files.Reply) (files : String → Except String ByteArray)
      (state : State) (out : HostOutput Msg Fx) (count : Count) : State × Count :=
    let count := { count with errors := count.errors ++ out.errors.map toString }
    let (state, count) := out.effects.foldl (init := (state, count)) fun (state, count) (id, fx) =>
      let count := match fx with
        | .shell (.pcm samples) => { count with sound := count.sound ++ samples }
        | _ => count
      drive p files state (answer files id fx) count
    match Runtime.continuation (ρ := Files.Reply) state out with
    | some next => drive p files state next count
    | none => (state, count)

/-- Start the app with the game at `path` on the command line, for `drive`. -/
def begin (s : Settings) (files : String → Except String ByteArray) : IO (State × Count) := do
  let p := program s
  let (state, out) := Runtime.start p (← config (init s).1)
  return drive.follow p files state out {}

/-- The inputs of the ownership test: readings one and two frames apart, and between them keys, a
pause, a reset, an open menu and About. -/
private def inputs : List (HostInput Msg Files.Reply) := Id.run do
  let tap := fun (key : LogicalKey) =>
    [HostInput.native (keyEvent key false), .native (keyEvent key true)]
  let mut now := 1
  let mut out := []
  for i in [0:40] do
    now := now + 1 + i % 2
    if i % 10 == 3 then out := .native (keyEvent (.character 'x') true) :: out
    if i % 10 == 6 then out := .native (keyEvent (.character 'x') false) :: out
    if i == 10 || i == 14 then out := tap (.character 'p') ++ out
    if i == 20 then out := tap (.character 'r') ++ out
    if i == 24 then out := tap (.function 1) ++ out
    if i == 26 then out := tap .escape ++ out
    if i == 30 then out := .retry [{ message := .menus (.show (some .file)) }] :: out
    if i == 34 then out := tap .escape ++ out
    out := .clock (at_ now) :: out
  return out.reverse

/-- D-e: the session has one owner through the whole program on lean-gtk's runtime, with the menu
bar, from a file read on: over 40 readings of the clock the console's buffers are never copied. A
model that is kept by somebody else shows that the test can see a copy. -/
def ownership : Case where
  name := "app.ownership"
  run := do
    let s := { settings with game := some "/games/test.nes" }
    let (state, count) ← begin s file
    let p := program s
    -- Two frames first: a new console's empty buffers are constants of the program, which the first
    -- write to them copies.
    let (state, count) := drive p file state (.clock (at_ 0)) count
    let (state, count) := drive p file state (.clock (at_ 1)) count
    let mut state := state
    let mut count := count
    let mut ran := 0
    let mut moved := 0
    for event in inputs do
      let before ← look state.model
      (state, count) := drive p file state event count
      let (hasRun, hasMoved) := compare before (← look state.model)
      if hasRun then ran := ran + 1
      if hasMoved then moved := moved + 1
    check s!"no error of the runtime, found {count.errors}" count.errors.isEmpty
    check s!"about 35 readings ran the game, found {ran}" (ran ≥ 34)
    check "sound went out" (count.sound.size > ran * 1400)
    check s!"no buffer moved, found {moved} moves" (moved == 0)
    let some front := state.front | throw (IO.userError "no picture at the end")
    let some game := state.model.shell.game | throw (IO.userError "no game at the end")
    check "the last picture shown is the session's"
      (belowBar front.surface == opaqueRgba game.session.rgb)
    let kept := state.model
    let now := state.host.clock.now
    let (next, _) := update (.shell (.frame ⟨now + Pace.period, Pace.period⟩)) kept
    check "the buffers of a shared session move"
      (compare (← look kept) (← look next) == (true, true))

/-- Row 7: the keys that `SRC/scripts/x11-leannes.sh` presses on a real display. After Ctrl+O Tab goes to the
scroll area, "Up", the list, and then through the files, here "bad.nes" and "test.nes"; from the
last file it goes to "Cancel" and "Open". -/
def chooserKeys : Case where
  name := "app.chooserKeys"
  run := do
    let r ← tap (← launch) (.character 'o') { control := true }
    let keys := List.replicate 5 LogicalKey.tab ++ [.enter, .tab, .tab, .enter]
    let r ← keys.foldlM (fun r k => tap r k) r
    check s!"the game runs, found \"{r.model.shell.title}\"" (r.model.shell.title == "LeanNES – test")

/-- Row 7, on a desktop without a file dialog: the app looks ten times a second what has become of the
dialog, hears that there is none, and opens the chooser in the window, which takes the same keys. -/
def noDialog : Case where
  name := "app.noDialog"
  run := do
    let mut r ← launch { settings with systemDialog := true }
    r ← tap r (.character 'o') { control := true }
    check "the dialog is asked for" (r.model.asking && !r.model.choosing)
    for n in [0:30] do
      if r.model.asking then r ← send r (.clock (at_ n))
    check "the chooser takes its place" (r.model.choosing && !r.model.asking)
    let keys := List.replicate 5 LogicalKey.tab ++ [.enter, .tab, .tab, .enter]
    r ← keys.foldlM (fun r k => tap r k) r
    check s!"the game runs, found \"{r.model.shell.title}\"" (r.model.shell.title == "LeanNES – test")

end GUITest.App
