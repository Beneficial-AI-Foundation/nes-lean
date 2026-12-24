import GUI.Shell
import LeanGtk.App.Audio
import LeanGtk.Driver.Audio

/-!
# `GUI.Sound`: the sound output

LeanNES plays its sound through lean-gtk, as one stream. On Linux lean-gtk talks to the sound server
(PulseAudio, or PipeWire with `pipewire-pulse`) over its local socket, without a library; on macOS it
uses Core Audio's queues (AudioToolbox). This module says what the stream is, turns the two sound
effects of `GUI.Shell` into lean-gtk's requests, and opens and ends the stream around the window.

## The samples

Signed 16-bit numbers, low byte first, one channel, 44 100 samples a second: the format of the sound
that `Play.Core` makes. lean-gtk aims at 80 ms of sound waiting in the device and keeps up to 250 ms
of its own. A write that would go beyond that drops everything that waits, and the sound goes on with
that write: one short gap, instead of sound that stays behind the picture.

## Without sound

A computer without a sound server or a sound device is no error: `Output.ready` is `false`, the menu
shows Sound off, and what is sent is thrown away. A device that is lost later is not reported to the
app: lean-gtk goes on in silence and says why in `log`.

## Two platforms

`withOutput` takes lean-gtk's `withSession` as an argument, because its two are chosen by import:
`Driver.Audio.withSession` for Linux, which `GUI.Main` uses, and `Driver.MacAudio.withSession`, which
only `GUI.MacRun` may import. The first also builds on macOS, where it finds no sound server: the X11
programs are silent there.
-/

namespace GUI.Sound

open LeanGtk

/-- How many samples are played each second. -/
def sampleRate : Nat := 44100

/-- How many bytes one sample is: 16 bits, the low byte first. -/
def bytesPerSample : Nat := 2

/-- The one stream of the program. The queue of 250 ms and what happens beyond it are lean-gtk's
defaults, written out because the app relies on them. -/
def player : Audio.Player Audio.Request where
  effect := id
  spec := { rate := sampleRate, channels := .mono, format := .s16le }
  cfg := { maxQueue := 250000000, overflow := .flush }

/-- The request that opens the stream. -/
def start : Audio.Request := .start player.id player.spec player.cfg

/-- The request for a sound effect of the app. -/
def request : Shell.Fx → Audio.Request
  | .pcm samples => .write player.id samples
  | .soundClear => .flush player.id

/-- An open sound output. -/
structure Output where
  /-- There was a sound device when the output was opened. -/
  ready : Bool
  /-- Hand over one request. It never waits for the device to play. -/
  send : Audio.Request → IO Unit
  /-- The state of the stream and its counters, in samples. -/
  status : IO Audio.Status

/-- The output of a program without sound. -/
def silent : Output := { ready := false, send := fun _ => pure (), status := pure {} }

/-- Carry out one sound effect of the app. -/
def Output.play (output : Output) (fx : Shell.Fx) : IO Unit := output.send (request fx)

/-- How long `withOutput` waits, in milliseconds, to hear whether there is a device. A server on this
computer answers in a few of them, and a missing one is known at once. -/
def patience : Nat := 500

/-- Ask for the status until the device has started or failed, at most `tries` times more, 5 ms apart. -/
private def settle (ask : IO Audio.Status) : Nat → IO Audio.Status
  | 0 => ask
  | tries + 1 => do
    let status ← ask
    if status.state != .starting then return status
    IO.sleep 5
    settle ask tries

/-- Open the sound output for the time of `use`. `session` is lean-gtk's `withSession` for this platform.
A device that has not answered in time counts as ready: it may only be slow. When `use` is over the
sound ends at once, or with `drain` after what still waits has been played, at most 3 s.

If lean-gtk cannot even begin a session, `use` runs with `silent`. An error of `use` itself is passed on. -/
def withOutput {α : Type} (session : Driver.Audio.Config → (Driver.Audio.Session → IO α) → IO α)
    (use : Output → IO α) (drain : Bool := false)
    (log : String → IO Unit := fun why => IO.eprintln s!"LeanNES: no sound: {why}") : IO α := do
  let begun ← IO.mkRef false
  try
    session { applicationName := "LeanNES", streamName := "game", log } fun sound => do
      begun.set true
      let ask : IO Audio.Status := return (← sound.handle (.query player.id)).getD {}
      discard <| sound.handle start
      let status ← settle ask (patience / 5)
      try
        use { ready := status.failure?.isNone && status.state != .closed
              send := fun r => discard (sound.handle r), status := ask }
      finally discard <| sound.handle (.stop player.id drain)
  catch e =>
    if ← begun.get then throw e
    log (toString e)
    use silent

end GUI.Sound
