import GUI.Hello
import GUI.Pace
import GUITest.Kit
import GUITest.Pace
import LeanGtk.App.Runtime
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts
import LeanGtk.Widgets.PixelView

/-!
# The session has one owner (GUI_PLAN.md D-e)

`Play.frame` updates the console in place only while nothing else refers to the session; with a
second reference it silently copies the console. This is a property of the compiled code, so the
test runs it: `gui-tests --ownership-probe` (a child process, because the runtime writes its
reports to stderr) plays 600 frames through a lean-gtk program that uses `GUI.Pace`, as the shell
does, and draws the picture at size 1 after every message. lean-gtk's suite `runtime.ownership` is the model.

Two independent signs are checked:

* `dbgTraceIfShared` at every frame message, on the model, the session, its picture, its sound,
  the console, the console's work RAM and the PPU's frame buffer;
* the addresses of the work RAM and of the PPU's frame buffer before and after `GUI.Pace.run`.
  A copy moves them. This also covers the second of two frames run in one go.

Both are first tried on a session that is shared on purpose, and must report it.

The game is `GUITest.Pace.game`, which has the PPU's rendering on, writes to work RAM all the
time and plays a tone, so the buffers watched are really written to.
-/

namespace GUITest.Ownership

open LeanGtk

/-- `address` in compiled code. -/
private unsafe def addressImpl {α : Type} (a : @& α) : USize := ptrAddrUnsafe a

/-- Where a value is in memory. Only for this test: not a function of the value. -/
@[implemented_by addressImpl]
private opaque address {α : Type} (a : @& α) : USize

/-- The addresses of the console's work RAM and of the PPU's frame buffer. -/
@[noinline] private def places (s : @& Play.Session) : USize × USize :=
  (address s.nes.ram, address s.nes.ppu.frame)

/-- What is watched; `watch` reports `<label>_<name>`. -/
private def watched : List String :=
  ["SESSION", "PICTURE", "SOUND", "CONSOLE", "RAM", "PPU_FRAME"]

/-- The PPU's frame buffer, and the PPU without it. A function of its own, so that the buffer is
no longer referred to by the PPU when it is looked at. -/
@[noinline] private def takeFrame (ppu : Nes.Ppu.State) : ByteArray × Nes.Ppu.State :=
  (ppu.frame, { ppu with frame := .empty })

/-- The last frame's sound, and the rest; see `takeFrame`. -/
@[noinline] private def takeSound (ds : Nes.Frontend.Downsampler) :
    ByteArray × Nes.Frontend.Downsampler :=
  (ds.out, { ds with out := .empty })

/-- The session unchanged, after a report on stderr for each watched part that is shared. It is
taken apart first and put together again: a part still in its place would count as shared. -/
@[noinline] private def watch (label : String) (s : Play.Session) : Play.Session :=
  let ⟨nes, ds, rgb⟩ := dbgTraceIfShared (label ++ "_SESSION") s
  let rgb := dbgTraceIfShared (label ++ "_PICTURE") rgb
  let (out, ds) := takeSound ds
  let ds := { ds with out := dbgTraceIfShared (label ++ "_SOUND") out }
  let ⟨cpu, ppu, cart, ram, ciram, pal, pads, bus, clkCpu, clkPpu, clkApu, clkOdd, frame, dma,
    resetLine, apu, dmcLeft, dmcAlign, ramSize, ciramSize, palSize⟩ :=
    dbgTraceIfShared (label ++ "_CONSOLE") nes
  let (picture, ppu) := takeFrame ppu
  let ppu := { ppu with frame := dbgTraceIfShared (label ++ "_PPU_FRAME") picture }
  ⟨⟨cpu, ppu, cart, dbgTraceIfShared (label ++ "_RAM") ram, ciram, pal, pads, bus, clkCpu, clkPpu,
    clkApu, clkOdd, frame, dma, resetLine, apu, dmcLeft, dmcAlign, ramSize, ciramSize, palSize⟩,
    ds, rgb⟩

/-- The model of the probe's program: what the shell's model has that matters here. -/
private structure Model where
  session : Play.Session
  clock : GUI.Pace.Clock := {}
  /-- Polls made so far: one for each frame run. -/
  polls : Nat := 0
  /-- Messages for which two frames were run. -/
  pairs : Nat := 0
  /-- Messages after which the work RAM or the PPU's frame buffer was somewhere else. -/
  moved : Nat := 0

/-- Buttons that change from frame to frame, so that picture and sound do too. -/
private def poll (polls : Nat) : UInt32 × Nat := ((polls % 251).toUInt32, polls + 1)

/-- `GUI.Pace.run`, and whether one of the two buffers moved. -/
@[noinline] private def runWatched (due polls : Nat) (session : Play.Session) :
    GUI.Pace.Ran Nat × Bool :=
  let before := places session
  let ran := GUI.Pace.run poll due polls session
  (ran, places ran.session != before)

/-- A frame message carries its time; the sound is an effect. -/
@[noinline] private def update (time : Instant) (model : Model) :
    Model × List (Cmd Instant ByteArray) :=
  let ⟨session, clock, polls, pairs, moved⟩ := dbgTraceIfShared "OWNERSHIP_SHARED_MODEL" model
  let session := watch "OWNERSHIP_SHARED" session
  let (clock, due) := clock.advance time
  let (⟨session, polls, sound⟩, hasMoved) := runWatched due polls session
  let pairs := if due == 2 then pairs + 1 else pairs
  let moved := if hasMoved then moved + 1 else moved
  (⟨session, clock, polls, pairs, moved⟩, if sound.isEmpty then [] else [.app sound])

/-- The picture at size 1, and nothing else. `init` is not used: `startOwned` gets the model. -/
private def program (seed : Play.Session) : Program Model Instant ByteArray Unit where
  init := ({ session := seed }, [])
  update := update
  scene m := Window "Ownership"
    (PixelView (.rgb24 m.session.rgb GUI.Hello.width GUI.Hello.height) .integerNearest)
  subscriptions _ := [.frames (·.time)]

/-- What the probe's run counts outside the model. -/
private structure Seen where
  published : Nat := 0
  samples : Nat := 0
  problems : List String := []

private abbrev State := Runtime.State Model Instant .default

/-- Hand `input` to the runtime with everything it leads to, acknowledging the sound effects as
the app's effect handler does. The state is passed on and never kept. -/
private partial def drive (p : Program Model Instant ByteArray Unit) (state : State)
    (input : HostInput Instant Unit) (seen : Seen) : State × Seen :=
  let (state, out) := Runtime.step p state input
  let seen := { seen with
    published := if out.published then seen.published + 1 else seen.published
    samples := out.effects.foldl (fun n (_, sound) => n + sound.size / 2) seen.samples
    problems := seen.problems ++ out.errors.map (s!"{repr ·}") }
  let (state, seen) := out.effects.foldl (init := (state, seen)) fun (state, seen) (id, _) =>
    drive p state (.acknowledge id) seen
  match Runtime.continuation (ρ := Unit) state out with
  | some next => drive p state next seen
  | none => (state, seen)

/-- Send clock readings until `frames` frames of the game have run: in turn one and two frames
apart, and at every hundredth reading six, of which four are dropped. -/
private partial def play (p : Program Model Instant ByteArray Unit) (frames : Nat)
    (reading now : Nat) (state : State) (seen : Seen) : State × Seen :=
  if state.model.polls ≥ frames then (state, seen) else
  let gap := if reading % 100 == 99 then 6 else 1 + reading % 2
  let now := now + gap * GUI.Pace.period
  let (state, seen) := drive p state (.clock now) seen
  play p frames (reading + 1) now state seen

/-- Opaque RGBA of packed RGB24: the picture as lean-gtk presents it at size 1. -/
private def opaqueRgba (rgb : ByteArray) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (rgb.size / 3 * 4)
  for i in [:rgb.size / 3] do
    bytes := (((bytes.push rgb[3 * i]!).push rgb[3 * i + 1]!).push rgb[3 * i + 2]!).push 255
  return bytes

/-- The frames of the game the probe plays. -/
private def frames : Nat := 600

/-- The child process, `gui-tests --ownership-probe`: exit code 0 when the run went as described
above. The reports of sharing are on stderr, for `sharing` to read. -/
def probe : IO UInt32 := do
  try
    let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
    -- The control: a session with a second owner. Every report must come, and both buffers move.
    let kept := Play.frame (← get "game" (Play.load Pace.game)) 0
    let control := watch "OWNERSHIP_CONTROL" kept
    let (ran, moved) := runWatched 1 0 control
    check "the buffers of a shared session move" moved
    check "the control ran" (ran.session.nes.clkCpu > kept.nes.clkCpu)
    -- The run. The session is made here and handed over.
    let size : Size := ⟨.ofPx GUI.Hello.width, .ofPx GUI.Hello.height⟩
    let cfg : Runtime.Config Instant .default := {
      context := { fonts, constraints := .tight size }
      target := { w := GUI.Hello.width, h := GUI.Hello.height }
      -- The default is longer than a frame of the game: messages one frame apart would be missed.
      host := { interval := GUI.Pace.period } }
    let p := program kept
    let (state, out) := Runtime.startOwned p cfg
      { session := Play.frame (← get "game" (Play.load Pace.game)) 0 }
    check "a first picture without an error" (out.published && out.errors.isEmpty)
    let (state, seen) := play p frames 0 0 state {}
    let model := state.model
    check s!"no error of the runtime, found {seen.problems.take 3}" seen.problems.isEmpty
    check s!"{frames} frames or one more, found {model.polls}"
      (model.polls == frames || model.polls == frames + 1)
    let singles := model.polls - 2 * model.pairs
    check s!"many messages ran one frame and many ran two, found {singles} and {model.pairs}"
      (singles ≥ 100 && model.pairs ≥ 100)
    check s!"some frames were dropped, found {model.clock.dropped}" (model.clock.dropped > 0)
    check s!"a picture for each message that ran a frame, found {seen.published}"
      (seen.published ≥ singles + model.pairs)
    check s!"the sound of all the frames, found {seen.samples} samples"
      (seen.samples ≥ model.polls * 733 && seen.samples ≤ model.polls * 735)
    check s!"no buffer moved, found {model.moved} moves" (model.moved == 0)
    let some front := state.front | throw (IO.userError "no picture at the end")
    check "the last picture shown is the session's"
      (front.surface.bytes == opaqueRgba model.session.rgb)
    IO.println s!"ownership probe: {model.polls} frames, {seen.published} pictures, \
      {singles} messages with 1 frame, {model.pairs} with 2, {model.clock.dropped} frames dropped"
    return 0
  catch e =>
    IO.eprintln s!"ownership probe: {e}"
    return 1

/-- No shared model, session, picture, sound, console, work RAM or PPU frame buffer over 600
frames; and the control's reports are all there, so the watching works. -/
def sharing : Case where
  name := "ownership.sharing"
  run := do
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString, args := #["--ownership-probe"] }
    let trace := out.stderr
    check s!"the probe ends well, found exit code {out.exitCode}: {trace.take 2000}"
      (out.exitCode == 0)
    for name in watched do
      check s!"a report of the control's shared {name}" (trace.contains s!"OWNERSHIP_CONTROL_{name}")
    check s!"nothing shared in the run, found {trace.take 2000}"
      (!trace.contains "OWNERSHIP_SHARED")

end GUITest.Ownership
