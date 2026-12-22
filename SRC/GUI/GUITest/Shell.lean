import GUI.Shell
import GUITest.Kit
import GUITest.Pace
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.Shell`: the game screen (GUI_PLAN.md section 4, rows 1, 3 and 5)

Most tests give messages to `update` directly. The pictures and the ownership test run the program
on lean-gtk's runtime, at size 1, without a display. The game is `GUITest.Pace.game`, whose
picture and sound depend on the buttons held.
-/

namespace GUITest.Shell

open LeanGtk GUI.Shell

/-- The time of game frame `n`. -/
private def at_ (n : Nat) : Instant := n * GUI.Pace.period

/-- The message of a frame of the display at the time of game frame `n`. -/
private def frameAt (n : Nat) : Msg := .frame ⟨at_ n, GUI.Pace.period⟩

/-- Give one message to the shell: the new model and the commands. -/
private def send (m : Model) (msg : Msg) : Model × List (Cmd Msg Fx) := update msg m

/-- Give messages to the shell in order: the last model, and all effects in order. -/
private def sendAll (m : Model) (msgs : List Msg) : Model × List Fx :=
  msgs.foldl (init := (m, [])) fun (m, fx) msg =>
    let (m, cmds) := send m msg
    (m, fx ++ cmds.filterMap fun | .app e => some e | _ => none)

/-- A key that types a character, at the place of X on X11 unless `code` says otherwise. -/
private def typed (c : Char) (down : Bool := true) (code : UInt32 := 200) : Msg :=
  .key { physical := code, logical := .character c, down }

/-- A key of the pad that types nothing. -/
private def arrow (code : UInt32) (logical : LogicalKey) (down : Bool := true) : Msg :=
  .key { physical := code, logical, down }

/-- What tells two sessions apart: CPU cycles, work RAM, picture and sound. -/
private def seen (s : Play.Session) : UInt64 × List UInt8 × ByteArray × ByteArray :=
  (s.nes.clkCpu, s.nes.ram.toList, s.rgb, s.ds.out)

/-- Opaque RGBA of packed RGB24. -/
private def opaqueRgba (rgb : ByteArray) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (rgb.size / 3 * 4)
  for i in [:rgb.size / 3] do
    bytes := (((bytes.push rgb[3 * i]!).push rgb[3 * i + 1]!).push rgb[3 * i + 2]!).push 255
  return bytes

/-- The test game at power on. -/
private def power : IO Play.Session := do get "game" (Play.load Pace.game)

/-- The shell with the test game just loaded, at size 1. -/
private def loaded : IO Model := do
  return (start (← power) "LeanNES – test" (.initial .x11 0)).1

/-- The game of a model, or fail the test. -/
private def gameOf (m : Model) : IO Game := do
  let some game := m.game | throw (IO.userError "no game in the model")
  return game

/-- Whether a game shows its session's picture. -/
private def showsSession (game : Game) : Bool :=
  (game.picture.map (·.image.bytes)) == some (opaqueRgba game.session.rgb)

/-- Row 1: the starting size on screens of many heights, by the rule of `window.tcl`; what the
View menu does; and size 2 for the file chooser at size 1 (D32). -/
def size : Case where
  name := "shell.size"
  run := do
    for (screen, n) in [(0, 1), (200, 1), (480, 1), (619, 1), (620, 2), (768, 2), (859, 2),
        (860, 3), (1080, 3), (1100, 3), (4000, 3)] do
      let found := (Model.initial .x11 screen).size
      check s!"size {n} on a screen {screen} high, found {found}" (found == n)
    let m := Model.initial .x11 1080
    for n in [1, 2, 3, 4] do
      let (m, cmds) := send m (.size n)
      check s!"size {n} is chosen, and nothing else happens" (m.size == n && cmds.isEmpty)
    for n in [0, 5] do
      check s!"there is no size {n}" ((send m (.size n)).1.size == 3)
    check "the chooser has at least size 2, and then the chosen size is back"
      ([1, 2, 3, 4].map (shownSize · true) == [2, 2, 3, 4] &&
        [1, 2, 3, 4].map (shownSize · false) == [1, 2, 3, 4])

/-- Row 1: the window asks for 256·n by 240·n, as its first, smallest and largest size, so it
cannot be resized by hand; a menu bar and an open chooser make it larger. -/
def window : Case where
  name := "shell.window"
  run := do
    let game ← loaded
    for m in [game, .initial .x11 0] do
      for n in [1, 2, 3, 4] do
        let m := { m with size := n }
        for (places, w, h) in [(({} : Places Msg), (256 * n : Nat), (240 * n : Nat)),
            ({ barHeight := 30 }, 256 * n, 240 * n + 30),
            ({ chooserOpen := true }, 256 * max 2 n, 240 * max 2 n)] do
          let s := scene places m
          let _ ← get "a valid window" s.checked
          let size : Option Size := some ⟨.ofPx w, .ofPx h⟩
          check s!"size {n}: a window fixed at {w} by {h}" (s.options.initial == size &&
            s.options.minimum == size && s.options.maximum == size && !s.options.fullScreen)
    check "the title is the game's" ((scene (μ := Msg) {} game).title == "LeanNES – test")
    check "without a game it is the app's"
      ((scene (μ := Msg) {} (.initial .x11 0)).title == "LeanNES")

/-- A step of the script of `byHand`: messages, then a frame message this many frames later, then
the keys each of the frames it runs must get. -/
private structure Step where
  msgs : List Msg := []
  gap : Nat := 1
  keys : List UInt32

/-- Some tens of frames with keys: X is held, let go (it counts for 30 ms more, two frames), a
tap, two buttons, opposite directions, two frames in one go, frames dropped, a reset. -/
private def script : List Step :=
  List.replicate 5 { keys := [0] } ++
  [{ msgs := [typed 'x'], keys := [0x01] }] ++ List.replicate 6 { keys := [0x01] } ++
  [{ msgs := [typed 'x' false], keys := [0x01] }, { keys := [0x01] }, { keys := [0] },
   { msgs := [typed 'z', typed 'z' false], keys := [0x02] }, { keys := [0x02] }, { keys := [0] },
   { msgs := [arrow 114 .right, typed 'z'], gap := 2, keys := [0x82, 0x82] },
   { msgs := [arrow 113 .left], keys := [0x02] },
   { msgs := [arrow 113 .left false], gap := 2, keys := [0x02, 0x02] },
   { gap := 2, keys := [0x82, 0x82] },
   { gap := 5, keys := [0x82, 0x82] },
   { msgs := [typed 'r'], gap := 2, keys := [0x282, 0x82] },
   { msgs := [.reset], keys := [0x282] }, { keys := [0x82] },
   { msgs := [.window (.focus false)], keys := [0] }] ++
  List.replicate 5 { gap := 2, keys := [0, 0] }

/-- D-e: the session, the picture and the sound are those of `Play.frame`, called by hand with the
keys written in the script. -/
def byHand : Case where
  name := "shell.byHand"
  run := do
    let mut m := (send (← loaded) (frameAt 100)).1
    let mut hand ← power
    let mut now := 100
    let mut frames := 0
    let mut pictures : List UInt64 := []
    for step in script do
      let (next, fx) := sendAll m step.msgs
      check "keys have no effect of their own" fx.isEmpty
      now := now + step.gap
      let (next, fx) := sendAll next [frameAt now]
      m := next
      let mut sound := ByteArray.empty
      for keys in step.keys do
        hand := Play.frame hand keys
        sound := sound ++ Play.pcm hand
        frames := frames + 1
        pictures := Nes.Frontend.fnv1a64 hand.rgb :: pictures
      let game ← gameOf m
      check s!"the session of {frames} calls of Play.frame" (seen game.session == seen hand)
      check s!"its picture after {frames} frames" (showsSession game)
      check s!"the sound of {step.keys.length} frame(s) after {frames} frames" (fx == [.pcm sound])
    check s!"some tens of frames, found {frames}" (frames ≥ 40)
    check "the keys change the picture" (pictures.eraseDups.length > 2)
    check s!"3 frames dropped, found {(← gameOf m).clock.dropped}"
      ((← gameOf m).clock.dropped == 3)
    let (same, fx) := sendAll m [frameAt now]
    check "a message without a due frame changes nothing"
      (fx.isEmpty && seen (← gameOf same).session == seen hand)

/-- Row 5: P and the menu pause a game: the queued sound is dropped, the session stands still, and
the time of the pause is not played afterwards. A key let go in the pause is up after it. -/
def pause : Case where
  name := "shell.pause"
  run := do
    let (m, _) := sendAll (← loaded) [frameAt 0, typed 'x', frameAt 1]
    let before := seen (← gameOf m).session
    let clear : List Fx := [.soundClear]
    for msg in [typed 'p', typed 'P', .pause true] do
      let (m, fx) := sendAll m [msg]
      check "paused, and the sound is dropped" (m.paused && fx == clear)
      check "no frame messages are needed" (!needsFrames m)
      let (m, _) := sendAll m [typed 'x' false]
      check "a key let go needs them" (needsFrames m)
      let (m, fx) := sendAll m [frameAt 2, frameAt 3, frameAt 50, frameAt 51]
      check "the game stands still, silently" (fx.isEmpty && seen (← gameOf m).session == before)
      check "the pad has settled" (!needsFrames m && m.pad.pressed == 0)
      let (m, fx) := sendAll m [typed 'p', frameAt 1000]
      check "it goes on, and the pause is not played"
        (!m.paused && fx.isEmpty && seen (← gameOf m).session == before && needsFrames m)
      let (m, fx) := sendAll m [frameAt 1001]
      let game ← gameOf m
      check "then one frame runs, with X up"
        (fx.length == 1 && seen game.session == seen (Play.frame (← stateAfterX) 0))
      check "no frame was dropped" (game.clock.dropped == 0)
    let (m, _) := sendAll m [typed 'p',
      .key { physical := 200, logical := .character 'p', down := true, «repeat» := true },
      typed 'p' false]
    check "holding P pauses once" m.paused
    let (none', fx) := sendAll (.initial .x11 0) [typed 'p', .pause true, typed 'r', .reset]
    check "nothing to pause or reset without a game"
      (!none'.paused && !none'.loaded && fx.isEmpty)
where
  /-- The session by hand after one frame with X held. -/
  stateAfterX : IO Play.Session := do return Play.frame (← power) 0x01

/-- Row 5: R and the menu press the console's reset button before the next frame, once; in a pause
when the game goes on. The queued sound is kept, as in the Tcl/Tk app. -/
def reset : Case where
  name := "shell.reset"
  run := do
    let (m, _) := sendAll (← loaded) ((List.range 10).map frameAt)
    let mut hand ← power
    for _ in [0:9] do hand := Play.frame hand 0
    let pressed := Play.frame hand 0x200
    check "a reset can be told from none" (seen pressed != seen (Play.frame hand 0))
    for msg in [typed 'r', typed 'R', .reset] do
      let (m, fx) := sendAll m [msg]
      check "nothing happens before the next frame"
        (fx.isEmpty && seen (← gameOf m).session == seen hand)
      let (after, _) := sendAll m [frameAt 10]
      check "the reset button is pressed" (seen (← gameOf after).session == seen pressed)
      let (after, _) := sendAll after [frameAt 11]
      check "for one frame" (seen (← gameOf after).session == seen (Play.frame pressed 0))
      let (after, _) := sendAll m [.pause true, frameAt 10, .pause false, frameAt 20, frameAt 21]
      check "after a pause too" (seen (← gameOf after).session == seen pressed)

/-- A new game takes the place of the old one: it runs from power on, not paused, without the
reset, the taps, the queued sound or the late frames of the old one. A held key stays held. -/
def newGame : Case where
  name := "shell.newGame"
  run := do
    let (m, _) := sendAll (← loaded) [frameAt 0, frameAt 9, typed 'x', typed 'z', typed 'z' false,
      typed 'r', typed 'p', frameAt 19, .size 2, .sound false]
    check "the old game is paused, with a reset waiting"
      (m.paused && m.game.any (·.reset) && m.game.any (·.clock.dropped == 7))
    let (m, fx) := start (← power) "LeanNES – other" m
    let game ← gameOf m
    check "the sound is dropped" (fx == [.soundClear])
    check "not paused, no reset, a new clock"
      (m.loaded && !m.paused && !game.reset && game.clock == {})
    check "its title" (m.title == "LeanNES – other")
    check "its first picture" (showsSession game && seen game.session == seen (← power))
    check "size and sound stay as chosen" (m.size == 2 && !m.sound)
    let (m, _) := sendAll m [frameAt 20, frameAt 21]
    check "X is held, the tap of Z is gone"
      (seen (← gameOf m).session == seen (Play.frame (← power) 0x01))

/-- Row 3: with the sound off the game runs on and no samples go out; turning it off drops the
queued ones. Nothing in the model depends on a sound device. -/
def sound : Case where
  name := "shell.sound"
  run := do
    let (m, fx) := sendAll (← loaded) [frameAt 0, frameAt 1]
    let hand := Play.frame (← power) 0
    check "sound is on at first, with the frame's samples"
      (m.sound && fx == [.pcm (Play.pcm hand)] && (Play.pcm hand).size > 1400)
    let (m, fx) := sendAll m [.sound false]
    check "turning it off drops the queued sound" (!m.sound && fx == [.soundClear])
    let (m, fx) := sendAll m [frameAt 2, frameAt 4]
    let hand := (List.range 3).foldl (fun s _ => Play.frame s 0) hand
    check "the game runs on without sound" (fx.isEmpty && seen (← gameOf m).session == seen hand)
    let (m, fx) := sendAll m [.sound true]
    check "turning it on does nothing by itself" (m.sound && fx.isEmpty)
    let (_, fx) := sendAll m [frameAt 5]
    check "then the next frame's samples go out" (fx == [.pcm (Play.pcm (Play.frame hand 0))])

/-- When the window loses the keyboard the game sees no button; gaining it changes nothing. A
close request ends the program. -/
def focus : Case where
  name := "shell.focus"
  run := do
    let (m, _) := sendAll (← loaded) [typed 'x', arrow 111 .up]
    check "two buttons held" (m.pad.pressed == 0x11)
    let (kept, _) := sendAll m [.window (.focus true)]
    check "still held" (kept.pad.pressed == 0x11)
    let (m, cmds) := send m (.window (.focus false))
    check "none held, and no command" (m.pad.pressed == 0 && cmds.isEmpty && !m.paused)
    let (m, _) := sendAll m [frameAt 0, frameAt 1]
    check "the game sees none"
      (seen (← gameOf m).session == seen (Play.frame (← power) 0))
    check "a close request quits" (match send m (.window .closeRequested) with
      | (_, [.quit]) => true
      | _ => false)

/-! ## On lean-gtk's runtime -/

/-- The driver's fonts. -/
private def fonts : IO (LayoutFonts .default) :=
  get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)

/-- The settings of a window of size `n`. -/
private def config (n : Nat) : IO (Runtime.Config Msg .default) := do
  return {
    context := { fonts := (← fonts), constraints := .tight (windowSize n) }
    target := { w := width * n, h := height * n }
    host := { interval := GUI.Pace.period } }

private abbrev Machine := Headless.Machine Model Msg Fx .default

/-- Send one input and fail on an error of the runtime; effects are acknowledged. -/
private partial def input (p : Program Model Msg Fx Empty) (m : Machine)
    (event : HostInput Msg Empty) : IO Machine := do
  let mut m ← get "input" (Headless.send p m event)
  let steps := m.steps
  for step in steps do
    if let some e := step.output.errors.head? then throw (IO.userError s!"runtime error: {repr e}")
    for (id, _) in step.output.effects do m ← input p m (.acknowledge id)
  return m

/-- Start the shell with `model` in a window of its size. -/
private def launch (model : Model) : IO (Program Model Msg Fx Empty × Machine) := do
  let p := program model
  let m ← get "start" (Headless.start p (← config model.size))
  check "no runtime error at the start" (m.steps.all (·.output.errors.isEmpty))
  return (p, m)

/-- D-e: at size 1 the window shows the session's picture, pixel for pixel, when the game is
loaded and after frames with a key held. -/
def picture : Case where
  name := "shell.picture"
  run := do
    let (p, m) ← launch (← loaded)
    let shown (m : Machine) : IO Bool := do
      let s ← get "surface" m.surface
      return s.w == 256 && s.h == 240 &&
        s.bytes == opaqueRgba (← gameOf m.state.model).session.rgb
    check "the title" (m.state.title == "LeanNES – test")
    check "the picture at power on" (← shown m)
    let first := (← get "surface" m.surface).bytes
    let mut m ← input p m (.native (.key { physical := 53, logical := .character 'x', down := true }))
    for n in [1:9] do
      m ← input p m (.clock (at_ n))
      check s!"the picture after clock reading {n}" (← shown m)
    -- The first reading only sets the clock's starting point.
    let hand := (List.range 7).foldl (fun s _ => Play.frame s 0x01) (← power)
    check "7 frames with X held" (seen (← gameOf m.state.model).session == seen hand)
    check "the picture has changed" ((← get "surface" m.surface).bytes != first)

/-- A node and all nodes under it. -/
private partial def nodes (t : LaidOut Msg .default) : List (LaidOut Msg .default) :=
  t :: t.children.toList.flatMap nodes

/-- Row 5: the "Paused" box is in the middle of the picture at each size, whole, and gone when the
game goes on. At size 1 the pixels: a white line around black, white letters, the picture
unchanged around the box. -/
def pausedBox : Case where
  name := "shell.pausedBox"
  run := do
    let running ← loaded
    let (model, _) := sendAll running [.pause true]
    let mut small : IRect := ⟨0, 0, 0, 0⟩
    for n in sizes do
      let place (m : Model) : IO (List (LaidOut Msg .default)) := do
        let content := view ({} : Places Msg) { m with size := n }
        let measured ← get "measure" ((build content.one).toLayout (← fonts))
        return nodes (← get "place" (measured.place (.tight (windowSize n)))).root
      let isText (t : LaidOut Msg .default) : Bool := t.source.props.text == "Paused"
      let all ← place model
      let some text := all.find? isText | throw (IO.userError s!"size {n}: no \"Paused\"")
      let some box := all.find? (·.source.props.background == some (Rgba.ofRgb 255 255 255))
        | throw (IO.userError s!"size {n}: no box")
      check s!"size {n}: the text is whole" (!text.box.overflow && !box.box.overflow)
      let r := Scale.one.snapRectAt ⟨0, 0⟩ box.frame
      if n == 1 then small := r
      check s!"size {n}: in the middle, found {repr r}"
        ((r.x0 + r.x1 - 256 * n).natAbs ≤ 1 && (r.y0 + r.y1 - 240 * n).natAbs ≤ 1)
      check s!"size {n}: inside the picture" (0 < r.x0 && 0 < r.y0)
      check s!"size {n}: no box while the game runs" (!(← place running).any isText)
    let (p, m) ← launch running
    let m ← input p m (.native (.key { physical := 33, logical := .character 'p', down := true }))
    let surface ← get "surface" m.surface
    let picture := opaqueRgba (← gameOf m.state.model).session.rgb
    let pixel (bytes : ByteArray) (x y : Nat) : List UInt8 :=
      (List.range 4).map fun k => bytes[4 * (256 * y + x) + k]!
    let white := [255, 255, 255, 255]
    let mut letters := 0
    for y in [0:240] do
      for x in [0:256] do
        let found := pixel surface.bytes x y
        let (ix, iy) := ((x : Int), (y : Int))
        let inBox := small.x0 ≤ ix && ix < small.x1 && small.y0 ≤ iy && iy < small.y1
        let onEdge := ix == small.x0 || ix + 1 == small.x1 || iy == small.y0 || iy + 1 == small.y1
        if !inBox then
          check s!"the picture at {x}, {y}, found {found}" (found == pixel picture x y)
        else if onEdge then check s!"the white line at {x}, {y}, found {found}" (found == white)
        else if ix ≤ small.x0 + 4 || ix + 5 ≥ small.x1 then
          check s!"black at {x}, {y}, found {found}" (found == [0, 0, 0, 255])
        else if found == white then letters := letters + 1
    check s!"white letters, found {letters} white pixels" (letters > 20)
    let m ← input p m (.native (.key { physical := 33, logical := .character 'p', down := false }))
    let m ← input p m (.native (.key { physical := 33, logical := .character 'p', down := true }))
    check "the whole picture is back" ((← get "surface" m.surface).bytes == picture)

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
  match m.game with
  | none => throw (IO.userError "no game in the model")
  | some game =>
    let nes := game.session.nes
    return { cycles := nes.clkCpu, ram := address nes.ram, picture := address nes.ppu.frame }

/-- Whether the game ran between two looks, and whether a buffer moved. -/
private def compare (a b : Look) : Bool × Bool :=
  (a.cycles != b.cycles, a.ram != b.ram || a.picture != b.picture)

/-- What the run on the runtime counted. -/
private structure Count where
  sounds : Nat := 0
  errors : Nat := 0

private abbrev State := Runtime.State Model Msg .default

/-- Hand `event` to the runtime with everything it leads to, acknowledging the effects. The state
is passed on and never kept. -/
private partial def drive (p : Program Model Msg Fx Empty) (state : State)
    (event : HostInput Msg Empty) (count : Count) : State × Count :=
  let (state, out) := Runtime.step p state event
  let count := { count with
    errors := count.errors + out.errors.length
    sounds := count.sounds + out.effects.size }
  let (state, count) := out.effects.foldl (init := (state, count)) fun (state, count) (id, _) =>
    drive p state (.acknowledge id) count
  match Runtime.continuation (ρ := Empty) state out with
  | some next => drive p state next count
  | none => (state, count)

/-- The inputs of the ownership test: readings one and two frames apart, with keys, a pause and
a reset between them. -/
private def inputs : List (HostInput Msg Empty) := Id.run do
  let key (c : Char) (down : Bool) : HostInput Msg Empty :=
    .native (.key { physical := 200, logical := .character c, down })
  let mut now := 0
  let mut out := []
  for i in [0:120] do
    now := now + 1 + i % 2
    if i % 10 == 3 then out := key 'x' true :: out
    if i % 10 == 6 then out := key 'x' false :: out
    if i == 50 || i == 60 then out := key 'p' false :: key 'p' true :: out
    if i == 80 then out := key 'r' false :: key 'r' true :: out
    out := .clock (at_ now) :: out
  return out.reverse

/-- The session has one owner through the shell's own `update`, `scene` and `subscriptions` on
lean-gtk's runtime: over 120 messages the console's buffers are never copied. A model that is
kept by somebody else shows that the test can see a copy. -/
def ownership : Case where
  name := "shell.ownership"
  run := do
    let kept := (sendAll (← loaded) [frameAt 0]).1
    let (next, _) := send kept (frameAt 1)
    check "the buffers of a shared session move"
      (compare (← look kept) (← look next) == (true, true))
    let p := program (.initial .x11 0)
    let cfg ← config 1
    -- One frame by hand first: a new console's empty buffers are constants of the program, which
    -- the first write to them copies.
    let (state, out) := Runtime.startOwned p cfg
      (start (Play.frame (← power) 0) "LeanNES – test" (.initial .x11 0)).1
    check "a first picture without an error" (out.published && out.errors.isEmpty)
    let mut state := state
    let mut count : Count := {}
    let mut ran := 0
    let mut moved := 0
    for event in inputs do
      let before ← look state.model
      (state, count) := drive p state event count
      let (hasRun, hasMoved) := compare before (← look state.model)
      if hasRun then ran := ran + 1
      if hasMoved then moved := moved + 1
    check s!"no error of the runtime, found {count.errors}" (count.errors == 0)
    check s!"about 109 messages ran the game, found {ran}" (ran ≥ 105)
    check s!"sound for each, found {count.sounds} effects" (count.sounds ≥ ran)
    check s!"no buffer moved, found {moved} moves" (moved == 0)
    let some front := state.front | throw (IO.userError "no picture at the end")
    check "the last picture shown is the session's"
      (front.surface.bytes == opaqueRgba (← gameOf state.model).session.rgb)

end GUITest.Shell
