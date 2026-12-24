import GUI.Main

/-!
# `leannes --measure`: how fast the window is (GUI_PLAN.md section 5, gate conditions 1 and 2)

    leannes --measure <game.nes> <size> <seconds>
    leannes --measure-toolkit <game.nes> <size>

For developers: `--help` does not name them, as that text is the one of the Tcl/Tk app (the test
`main.texts`). `main` here takes these two and gives everything else to `GUI.Main.main`; so
`GUI.Main` need not know this module, which imports it.

Neither opens a sound device. The sound of every frame is made and handed over as in the app, and
then thrown away.

## `--measure`

Runs the app, `GUI.Main.program` on `GUI.Main.runX11`, on the X server that `DISPLAY` names. The
screen must have room for the size. After `seconds` of real time from the game's first frame it
chooses File > Quit by itself and prints one line (`Summary.line`).

The app's own count of dropped frames is not enough: lean-gtk passes on at most 100 ms of a longer
stall (`Host.Config.frameCap`), so the app never hears of the rest. The frames that were due are
therefore counted with the real clock, in the effect handler. `Tally` travels there with the sound
of a frame message, the effect that the app sends anyway.

A game whose picture stands still needs no drawing and is no fair test, so the line also says for how
many frame messages the picture changed.

## `--measure-toolkit`

The toolkit's share of a frame, without a display: the time of `Runtime.step` for a frame message
that puts a new picture of the real game into the app's model, after `--toolkit-3x` of lean-gtk's
`apps/NesShellDemo.lean`. The emulator runs outside the timed step, and so does the conversion of
its picture to lean-gtk's `PixelStore`; both are timed on their own. What a real display adds, the
runtime for several windows and the way to the X server, is not in it. The pixels drawn are compared with
the game's picture after each step, so the work is known to be done. It is measured with the menu bar in the
window (X11), without it (the Mac), and without it on a Retina screen, where a point is two pixels wide.
Then come the times for one whole picture of what stands still or covers the game (`stills`).
-/

namespace GUI.Measure

open LeanGtk

/-! ## The command line -/

/-- What to measure. -/
inductive Request where
  /-- The app on a display. -/
  | app (game : String) (size seconds : Nat)
  /-- The toolkit's share of a frame. -/
  | toolkit (game : String) (size : Nat)
  deriving DecidableEq, Repr

/-- How to call it. -/
def usage : String :=
  "Usage: leannes --measure <game.nes> <size> <seconds>    size 1 to 4, 1 to 3600 seconds\n" ++
  "       leannes --measure-toolkit <game.nes> <size>\n" ++
  "No sound device is opened.\n"

/-- Read the arguments: `none` if they are not for this module. -/
def parse (args : List String) : Option (Except String Request) :=
  let size (word : String) : Except String Nat :=
    match word.toNat? with
    | some n => if Shell.sizes.contains n then .ok n else .error "the size is 1, 2, 3 or 4"
    | none => .error "the size is 1, 2, 3 or 4"
  match args with
  | ["--measure", game, n, seconds] => some do
    let n ← size n
    match seconds.toNat? with
    | some s =>
      if 1 ≤ s && s ≤ 3600 then return .app game n s else throw "the time is 1 to 3600 seconds"
    | none => throw "the time is 1 to 3600 seconds"
  | ["--measure-toolkit", game, n] => some (return .toolkit game (← size n))
  | word :: _ =>
    if word == "--measure" || word == "--measure-toolkit" then some (.error "wrong arguments")
    else none
  | [] => none

/-! ## Arithmetic -/

/-- `n / d` with `places` decimals, rounded down; 0 if `d` is 0. -/
def decimal (n d places : Nat) : String :=
  let scaled := n * 10 ^ places / d
  let part := toString (scaled % 10 ^ places)
  s!"{scaled / 10 ^ places}." ++ "".pushn '0' (places - part.length) ++ part

/-- Nanoseconds as milliseconds with three decimals. -/
def ms (time : Nat) : String := decimal time 1000000 3

/-- The middle value, or the mean of the two in the middle; 0 of nothing. -/
def median (times : Array Nat) : Nat :=
  let sorted := times.qsort (· < ·)
  let n := sorted.size
  if n == 0 then 0 else (sorted[(n - 1) / 2]! + sorted[n / 2]!) / 2

/-- What the app has done so far, counted in its update function. -/
structure Tally where
  /-- Frame messages. -/
  messages : Nat := 0
  /-- Frames of the game that were run. -/
  run : Nat := 0
  /-- Frames that the app's clock dropped. -/
  dropped : Nat := 0
  /-- Frame messages after which the picture was another one. -/
  changed : Nat := 0
  deriving DecidableEq, Repr

/-- The clock's readings in the effect handler. -/
structure Watch where
  /-- When the first frame's sound came, and the count then. -/
  first : Option (Nat × Tally) := none
  /-- The latest one. -/
  last : Nat × Tally := (0, {})
  /-- The longest time between two of them. -/
  longest : Nat := 0
  deriving Repr

/-- One more reading, at time `now` in nanoseconds. -/
def Watch.add (w : Watch) (now : Nat) (tally : Tally) : Watch :=
  match w.first with
  | none => { first := some (now, tally), last := (now, tally) }
  | some _ => { w with last := (now, tally), longest := max w.longest (now - w.last.1) }

/-- The time from the first reading to the latest. -/
def Watch.elapsed (w : Watch) : Nat := w.last.1 - (w.first.getD w.last).1

/-- The result of `--measure`. Times are in nanoseconds. -/
structure Summary where
  size : Nat
  /-- From the first frame message that ran a frame to the last. -/
  elapsed : Nat
  /-- Frames of the game due in this time at 60.0988 a second. -/
  due : Nat
  /-- Frames run after the first message. -/
  run : Nat
  /-- Those of the missing ones that the app's own clock counted. -/
  counted : Nat
  messages : Nat
  changed : Nat
  /-- The longest time between two frame messages. -/
  longest : Nat
  /-- Pictures sent to the X server, from the window's first one on, and the time from the first to
  the last of them. -/
  pictures : Nat
  span : Nat
  deriving DecidableEq, Repr

/-- Put the counts together. What the first message ran was due before it. -/
def summary (size : Nat) (w : Watch) (pictures span : Nat) : Summary :=
  let first := (w.first.getD w.last).2
  let last := w.last.2
  { size, elapsed := w.elapsed, due := Pace.frameUnits w.elapsed / 1000000000
    run := last.run - first.run, counted := last.dropped - first.dropped
    messages := last.messages - first.messages, changed := last.changed - first.changed
    longest := w.longest, pictures, span }

/-- Frames that were due and not run. -/
def Summary.dropped (s : Summary) : Nat := s.due - s.run

/-- One line of `name=value`, for people and programs. `pictures_over_ms` is longer than `elapsed_ms`:
it begins with the empty window and ends when the window is closed. -/
def Summary.line (s : Summary) : String :=
  s!"measure: size={s.size} elapsed_ms={ms s.elapsed} due={s.due} run={s.run} dropped={s.dropped} \
    dropped_by_app_clock={s.counted} messages={s.messages} changed={s.changed} \
    longest_gap_ms={ms s.longest} pictures={s.pictures} pictures_over_ms={ms s.span} \
    pictures_per_s={decimal ((s.pictures - 1) * 1000000000) s.span 3} sound=off"

/-! ## `--measure`: the app on a display -/

/-- The app's model and the count. The app is `Main.program`, or that with something around it. -/
structure Model (σ : Type) where
  main : σ
  tally : Tally := {}

/-- An effect of the app. With the first one of a frame message goes the count so far. -/
structure Fx (ε : Type) where
  inner : ε
  tally : Option Tally := none

/-- An answer to the app, or the end of the measurement. -/
inductive Reply (ρ : Type) where
  | inner (reply : ρ)
  | stop

/-- The app's commands as commands of the program below. -/
private def wrap {ε : Type} (tally : Option Tally) :
    List (Cmd App.Msg ε) → List (Cmd App.Msg (Fx ε))
  | [] => []
  | .app fx :: rest => .app ⟨fx, tally⟩ :: wrap none rest
  | .task job :: rest => .task job :: wrap tally rest
  | .after delay msg :: rest => .after delay msg :: wrap tally rest
  | .clipboardWrite act text :: rest => .clipboardWrite act text :: wrap tally rest
  | .clipboardRead reply :: rest => .clipboardRead reply :: wrap tally rest
  | .openURI act uri :: rest => .openURI act uri :: wrap tally rest
  | .notify act request :: rest => .notify act request :: wrap tally rest
  | .removeNotification act id :: rest => .removeNotification act id :: wrap tally rest
  | .openDialog act request :: rest => .openDialog act request :: wrap tally rest
  | .startDrag act text :: rest => .startDrag act text :: wrap tally rest
  | .focus id :: rest => .focus id :: wrap tally rest
  | .scrollTo id offset animation :: rest => .scrollTo id offset animation :: wrap tally rest
  | .announce text :: rest => .announce text :: wrap tally rest
  | .closeWindow :: rest => .closeWindow :: wrap tally rest
  | .quit :: rest => .quit :: wrap tally rest

/-- The bytes of the picture that is shown. A copy of the session's, so holding it copies nothing. -/
private def shown (m : App.Model) : Option ByteArray :=
  m.shell.game.bind fun game => game.picture.map (·.image.bytes)

/-- The game's clock. -/
private def clock (m : App.Model) : Pace.Clock :=
  (m.shell.game.map (·.clock)).getD {}

/-- One message for the app `p`, whose model holds that of `GUI.App` at `app`, and the count. The model is
taken apart, so that the session keeps its one owner. -/
def update {σ ε ρ : Type} (p : Program σ App.Msg ε ρ) (app : σ → App.Model) (msg : App.Msg)
    (m : Model σ) : Model σ × List (Cmd App.Msg (Fx ε)) :=
  let ⟨main, tally⟩ := m
  match msg with
  | .shell (.frame info) =>
    let due := ((clock (app main)).advance info.time).2
    let before := shown (app main)
    let (main, cmds) := p.update msg main
    let tally := {
      messages := tally.messages + 1, run := tally.run + due, dropped := (clock (app main)).dropped
      changed := if shown (app main) == before then tally.changed else tally.changed + 1 }
    (⟨main, tally⟩, wrap (some tally) cmds)
  | msg =>
    let (main, cmds) := p.update msg main
    (⟨main, tally⟩, wrap none cmds)

/-- The app `p` with the count. -/
def program {σ ε ρ : Type} (p : Program σ App.Msg ε ρ) (app : σ → App.Model) :
    Program (Model σ) App.Msg (Fx ε) (Reply ρ) where
  init := let (main, cmds) := p.init; ({ main }, wrap none cmds)
  update := update p app
  scene m := p.scene m.main
  subscriptions m := p.subscriptions m.main
  onEffect id
    | .inner reply => p.onEffect id reply
    | .stop => some (.menus (.choose .quit))

/-- `Main.program` starting at this size. -/
def sized (p : Program Main.Model App.Msg Main.Fx Files.Reply) (size : Nat) :
    Program Main.Model App.Msg Main.Fx Files.Reply :=
  { p with init := let (main, cmds) := p.init; ({ main with app.shell.size := size }, cmds) }

/-- Carry out an effect with the app's own handler, and read the clock when a count comes with it.
After `limit` nanoseconds the answer ends the program. -/
def perform {ε ρ : Type} (inner : ε → IO (Option ρ)) (watch : IO.Ref Watch) (limit : Nat)
    (fx : Fx ε) : IO (Option (Reply ρ)) := do
  let reply ← inner fx.inner
  if let some tally := fx.tally then
    -- lean-gtk can be many frames late with an answer, so the end is not the end of the messages.
    if (← watch.get).elapsed ≥ limit then return some .stop
    let now ← IO.monoNanosNow
    watch.modify (·.add now tally)
    if (← watch.get).elapsed ≥ limit then return some .stop
  return reply.map .inner

/-- Read a game here first: the app would show a box for a bad file and wait. -/
def load (game : String) : IO Play.Session := do
  match Files.loadBytes (← Main.readGame game) with
  | .ok session => return session
  | .error reason => throw (.userError reason)

/-- Run the app and return what was measured. -/
def measureApp (game : String) (size seconds : Nat) : IO Summary := do
  discard <| load game
  let settings : App.Settings := {
    backend := .x11, version := Main.version, game := some game, soundDevice := false }
  let watch ← IO.mkRef {}
  let icons := (Main.iconImages (Main.iconFile ())).toOption.getD #[]
  let started ← IO.mkRef []
  let stats ← Main.runX11 (program (sized (Main.program settings) size) (·.app)) icons App.host
    (perform (Main.carryOut Sound.silent started .none) watch (seconds * 1000000000))
  let watch ← watch.get
  if watch.elapsed == 0 then throw (.userError "the window was closed before two frames were run")
  return summary size watch stats.frames stats.elapsed

/-! ## `--measure-toolkit`: one step of the runtime -/

/-- Apply a function when this action runs. Not inlined: the compiler may move a pure computation
to where its value is used, which here is behind the second reading of the clock. -/
@[noinline] def apply {α β : Type} (f : α → β) (a : α) : IO β := pure (f a)

/-- The value of a function and the nanoseconds it took. -/
def timed {α β : Type} (f : α → β) (a : α) : IO (β × Nat) := do
  let start ← IO.monoNanosNow
  let b ← apply f a
  let stop ← IO.monoNanosNow
  return (b, stop - start)

/-- The buttons pressed in frame `n`: Start for a few frames, then one direction after the other.
Without them the picture of many games stands still. -/
def keys (n : Nat) : UInt32 :=
  if n % 64 < 4 then 0x08
  else if n % 16 < 8 then #[0x10, 0x40, 0x20, 0x80][n / 16 % 4]!
  else 0

/-- The app with a game, at this size, whose frame message only puts `picture` in the model. -/
private def replay (first : App.Model) (picture : Option PixelStore) :
    Program App.Model App.Msg App.Fx Files.Reply :=
  { App.program { version := Main.version } with
    init := (first, [])
    update := fun msg m => match msg with
      | .shell (.frame _) => ({ m with shell.game := m.shell.game.map ({ · with picture }) }, [])
      | _ => (m, []) }

/-- The pixels of `rgb` (packed RGB, 256 by 240), each `n` by `n` large, as opaque RGBA. -/
def enlarged (rgb : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * n * n * Shell.width * Shell.height)
  for y in [0:Shell.height] do
    let mut row := ByteArray.emptyWithCapacity (4 * n * Shell.width)
    for x in [0:Shell.width] do
      let i := 3 * (y * Shell.width + x)
      for _ in [0:n] do
        row := (((row.push rgb[i]!).push rgb[i + 1]!).push rgb[i + 2]!).push 255
    for _ in [0:n] do out := out ++ row
  return out

/-- What `toolkit` measured, in nanoseconds. -/
structure Toolkit where
  /-- `Runtime.step`, for each changed picture. -/
  steps : Array Nat := #[]
  /-- `Play.frame`, for each frame of the game. -/
  frames : Array Nat := #[]
  /-- `Shell.pictureOf`, for each changed picture. -/
  pictures : Array Nat := #[]

/-- lean-gtk's runtime for a window of the app in this state, where a point is `scale` pixels wide. -/
private def runtime (m : App.Model) (scale : Nat) : IO (Runtime.Config App.Msg .default) := do
  let window := App.windowSize m
  let some factor := Scale.ofRat? scale | throw (.userError "a scale of 0")
  let pixels := fun (length : Len) => (Scale.one.edge length).toNat * scale
  return {
    context := { fonts := ← Driver.startupFonts none, scale := factor, constraints := .tight window }
    target := { w := pixels window.w, h := pixels window.h }, host := App.host }

/-- Time `samples` changed pictures of the game, after one that is not counted. With the backend
`.x11` there is a menu bar above the picture, with `.mac` there is none. A point is `scale` pixels
wide. -/
def toolkit (game : String) (backend : Pad.Backend) (size samples : Nat) (scale : Nat := 1) :
    IO Toolkit := do
  let app := (App.init { backend, version := Main.version }).1
  let (shell, _) := Shell.start (← load game) "measure" { app.shell with size }
  let first := { app with shell }
  let bar := Menus.barHeight backend * scale
  let zoom := size * scale
  let (w, h) := (Shell.width * zoom, Shell.height * zoom + bar)
  let config ← runtime first scale
  let checked := fun (out : HostOutput App.Msg App.Fx) => do
    if let some e := out.errors.head? then throw (IO.userError (toString e))
  let start := replay first (first.shell.game.bind (·.picture))
  let mut (state, out) := Runtime.start start config
  checked out
  -- The first reading of the clock only sets the starting point.
  (state, out) := Runtime.step start state (.clock Pace.period)
  checked out
  let mut session ← load game
  let mut last := session.rgb
  let mut result : Toolkit := {}
  let mut ticks := 1
  -- 20 seconds of the game are enough to find them.
  for n in [0:1200] do
    if result.steps.size == samples then break
    let (next, time) ← timed (Play.frame · (keys n)) session
    session := next
    result := { result with frames := result.frames.push time }
    if session.rgb == last then continue
    last := session.rgb
    let (picture, convert) ← timed Shell.pictureOf session
    ticks := ticks + 1
    let p := replay first picture
    let event : HostInput App.Msg Files.Reply := .clock (ticks * Pace.period)
    let (stepped, time) ← timed (Runtime.step p · event) state
    state := stepped.1
    checked stepped.2
    let some front := state.front | throw (.userError "nothing is shown")
    let place := 4 * w * bar
    unless stepped.2.published && front.surface.w == w && front.surface.h == h &&
        front.surface.bytes.extract place (place + 4 * w * zoom * Shell.height)
          == enlarged last zoom do
      throw (.userError s!"frame {n}: the window does not show the game's picture")
    -- The first one warms up.
    if ticks > 2 then
      result := { result with
        steps := result.steps.push time, pictures := result.pictures.push convert }
  if result.steps.size < samples then
    throw (.userError s!"only {result.steps.size} pictures changed")
  return result

/-- One line for people and programs. -/
def Toolkit.line (t : Toolkit) (size : Nat) (bar : Bool) (scale : Nat := 1) : String :=
  s!"toolkit: size={size} pixels_a_point={scale} menu_bar={if bar then "yes" else "no"} changed={t.steps.size} \
    of_frames={t.frames.size} step_median_ms={ms (median t.steps)} \
    convert_median_ms={ms (median t.pictures)} emulator_median_ms={ms (median t.frames)} \
    emulator_max_ms={ms (t.frames.foldl max 0)} \
    step_samples_ms={",".intercalate (t.steps.toList.map ms)}"

/-- What can cover the window or take the place of the game, with its name: the time for one whole picture
of each, in nanoseconds. These pictures stand still, except for a sheet over a running game. -/
def stills (game : String) (size scale : Nat) : IO (List (String × Nat)) := do
  let empty := (App.init { backend := .mac, version := Main.version }).1
  let empty := { empty with shell.size := size }
  let (shell, _) := Shell.start (← load game) "measure" empty.shell
  let playing := { empty with shell }
  let paused := (App.update (.shell (.pause true)) playing).1
  [("start", empty), ("start+keys", (App.update (.start (.show .keys)) empty).1), ("paused", paused),
      ("game+about", (App.update (.start (.show .about)) playing).1)].mapM fun (name, m) => do
    let config ← runtime m scale
    let ((state, out), time) ← timed (Runtime.start (replay m (m.shell.game.bind (·.picture)))) config
    if let some e := out.errors.head? then throw (IO.userError (toString e))
    unless state.front.isSome do throw (.userError "nothing is shown")
    return (name, time)

/-! ## The program -/

/-- Measure, and print the result. The exit code is 1 when something fails. -/
def run (request : Request) : IO UInt32 := do
  try
    match request with
    | .app game size seconds => IO.println (← measureApp game size seconds).line
    | .toolkit game size =>
      for backend in [Pad.Backend.x11, .mac] do
        for scale in if backend == .mac then [1, 2] else [1] do
          let t ← toolkit game backend size 10 scale
          IO.println (t.line size (Menus.barHeight backend != 0) scale)
          (← IO.getStdout).flush
      for scale in [1, 2] do
        let times := (← stills game size scale).map fun (name, time) => s!" {name}_ms={ms time}"
        IO.println s!"stills: size={size} pixels_a_point={scale}{"".intercalate times}"
        (← IO.getStdout).flush
    return 0
  catch e => Main.fail s!"measure: {e}"

/-- LeanNES with the two options for measuring. Returns the exit code, as `GUI.Main.main`. -/
def main (args : List String) : IO UInt32 := do
  match parse args with
  | none => Main.main args
  | some (.error reason) => IO.eprint s!"LeanNES: {reason}\n\n{usage}"; return 2
  | some (.ok request) => run request

end GUI.Measure
