import GUI.Audio
import LeanGtk.Driver.Run
import LeanGtk.Widgets.PixelView

/-!
# `leannes-hello`: one window with a fixed test picture, or one second of a fixed tone

The smallest program on lean-gtk that does what the emulator window needs first: it hands a
256×240 RGB24 buffer (the format of `Play.Session.rgb`) to a `PixelView` and shows it through
lean-gtk's driver. It does not use the emulator. `GUITest.Hello` runs the same program on the
headless runtime.

`LeanGtk.Driver.run` is lean-gtk's X11 client, the entry point its own demos use on every
platform. A native macOS window is a different entry point, `LeanGtk.Driver.Mac.run`, which
lean-gtk's `scripts/macos-lean.sh` links outside Lake; this program does not use it.

With `--tone` the program opens no window and needs no display: it plays a fixed tone through
`GUI.Audio`, the way the app will play a game's sound, a frame's samples at a time.
`GUITest.Audio` checks the tone's samples.
-/

namespace GUI.Hello

open LeanGtk

/-- The picture's width in pixels: one NES frame. -/
def width : Nat := 256

/-- The picture's height in pixels: one NES frame. -/
def height : Nat := 240

/-- The eight colour bars from left to right: grey, yellow, cyan, green, magenta, red, blue,
black, at three quarters of full brightness. -/
def bars : Array (UInt8 × UInt8 × UInt8) :=
  #[(192, 192, 192), (192, 192, 0), (0, 192, 192), (0, 192, 0),
    (192, 0, 192), (192, 0, 0), (0, 0, 192), (0, 0, 0)]

/-- The colour (red, green, blue) of the test picture at column `x`, row `y`, counted from the
top left corner. Every part can be told from the others, and the lower two say where they are:

* the outermost pixels all round (column 0 and 255, row 0 and 239) are white;
* rows 1 to 159 are the eight colour bars of `bars`, each 32 columns wide;
* rows 160 to 199 are a grey ramp: each channel is the column number;
* rows 200 to 238 give the position: red is the column, green the row, blue 255 − column. -/
def colourAt (x y : Nat) : UInt8 × UInt8 × UInt8 :=
  if x == 0 || y == 0 || x + 1 == width || y + 1 == height then (255, 255, 255)
  else if y < 160 then bars[x / 32]?.getD (0, 0, 0)
  else if y < 200 then (x.toUInt8, x.toUInt8, x.toUInt8)
  else (x.toUInt8, y.toUInt8, (255 - x).toUInt8)

/-- The test picture as 256×240 RGB24: three bytes a pixel, rows from the top, 184 320 bytes.
This is fixed data: a closed term, computed once when the program starts and then kept. -/
def picture : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (width * height * 3)
  for y in [:height] do
    for x in [:width] do
      let (r, g, b) := colourAt x y
      bytes := ((bytes.push r).push g).push b
  return bytes

/-- The window's title. -/
def title : String := "LeanNES hello"

/-- The program: no state, no messages of its own, one window holding the picture at a whole
zoom. It subscribes to nothing, so lean-gtk closes the window when the user asks. -/
def program : Program Unit Unit Empty Unit where
  init := ((), [])
  update := fun _ model => (model, [])
  scene := fun _ => Window title
    (PixelView (.rgb24 picture width height) .integerNearest (label := some "Test picture"))

/-- The driver's settings: a window of the picture's size. With `seconds`, the program stops by
itself that long after the picture was first sent to the display. -/
def config (seconds : Option Nat := none) : Driver.Config where
  size := ⟨.ofPx width, .ofPx height⟩
  background := .ofRgb 0 0 0
  applicationName := "LeanNES"
  stopAfter := seconds.map (· * 1000000000)

/-- The pitch of the tone: 440 waves a second, the note A. -/
def toneHz : Nat := 440

/-- The height of the tone's wave: its samples lie between −8820 and 8820, about 27 % of the
largest 16-bit sample. -/
def tonePeak : Nat := 8820

/-- Sample `n` of the tone, counted from 0, at `Audio.sampleRate` (44 100) samples a second: a
triangle wave of `toneHz` waves a second and height `tonePeak`. It starts at 0, rises to the
peak in a quarter of a wave, falls to minus the peak in the next half, and rises to 0 again.

The place in the wave is `p = (440 · n) mod 44100`, in 44 100ths of a wave. The sample is
`8820 · t / 11025`, where `t = p` in the first quarter (`p < 11025`), `t = 22050 − p` in the
middle half (`p < 33075`) and `t = p − 44100` in the last quarter. The division leaves no
remainder: `p` is always a multiple of 20, so `t` is a multiple of 10 and the sample,
`4 · t / 5`, a multiple of 8. The tone is whole-number arithmetic only, the same on every
computer, and repeats every 2205 samples. -/
def toneSample (n : Nat) : Int :=
  let rate : Int := Audio.sampleRate
  let p : Int := (toneHz * n % Audio.sampleRate : Nat)
  let t := if p < rate / 4 then p else if p < 3 * rate / 4 then rate / 2 - p else p - rate
  tonePeak * t / (rate / 4)

/-- The `count` samples of the tone from sample `first` on, as the bytes `Audio.push` takes:
two bytes a sample, the low byte first, a negative sample as 65536 plus the sample. -/
def toneBytes (first count : Nat) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (Audio.bytesPerSample * count)
  for n in [first : first + count] do
    let u := (toneSample n % 65536).toNat
    bytes := (bytes.push u.toUInt8).push (u / 256).toUInt8
  return bytes

/-- The samples in one piece of the tone: a sixtieth of a second, as the emulator makes about
735 samples for one frame. -/
def tonePieceSamples : Nat := 735

/-- The pieces `--tone` plays: 60 pieces of 735 samples are one second, 88 200 bytes. -/
def tonePieces : Nat := 60

/-- Piece `k` of the tone, counted from 0: 1470 bytes. The pieces follow one another without a
gap, so pieces 0 to 59 in a row are `toneBytes 0 44100`. -/
def tonePiece (k : Nat) : ByteArray := toneBytes (k * tonePieceSamples) tonePieceSamples

/-- Wait until the clock of `IO.monoNanosNow` shows `due` nanoseconds or more. -/
private def sleepUntil (due : Nat) : IO Unit := do
  let now ← IO.monoNanosNow
  if now < due then IO.sleep ((due - now + 999999) / 1000000).toUInt32

/-- `--tone`: play the tone for one second and return the exit code 0. Without a sound device
it says so and returns 0 at once: a computer without sound is not an error.

The device keeps at most about 100 ms of sound waiting and drops the rest, so the second is
not pushed at once: piece `k` is pushed `k` sixtieths of a second after the start, by the
clock, as the app pushes the samples of each frame. `audio.h` has no way to wait until the
device has played what it holds, so the program ends 200 ms after the second is over. -/
def playTone : IO UInt32 := do
  unless ← Audio.openDevice do
    IO.println "leannes-hello: no sound device: the tone is not played"
    return 0
  IO.println s!"leannes-hello: sound device ready: a {toneHz} Hz tone for one second"
  (← IO.getStdout).flush
  let second := 1000000000
  let start ← IO.monoNanosNow
  for k in [:tonePieces] do
    sleepUntil (start + k * second / tonePieces)
    Audio.push (tonePiece k)
  sleepUntil (start + second + second / 5)
  return 0

/-- What `--help` prints, and what a wrong argument gets. -/
private def usage : String :=
  "usage: leannes-hello [--seconds N | --tone]\n\
   Shows a 256x240 test picture in a window until the window is closed,\n\
   or for N seconds (1 to 3600) after the picture is first shown.\n\
   With --tone it opens no window: it plays a 440 Hz tone for one second\n\
   through the sound device, or says that there is none."

/-- Run the program. With `--tone` it plays the tone (`playTone`) and needs no display.
Otherwise it shows the picture on the display named by `DISPLAY`. Returns the exit code: the
driver's (0 after a normal close), 1 when the display cannot be used, 2 for arguments it does
not understand. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  if args == ["--tone"] then
    return ← playTone
  -- `none`: the arguments are not understood; `some none`: run until the window is closed.
  let parsed : Option (Option Nat) := match args with
    | [] => some none
    | ["--seconds", n] => (n.toNat?.filter fun s => 1 ≤ s && s ≤ 3600).map some
    | _ => none
  let some seconds := parsed
    | IO.eprintln usage
      return 2
  try
    let stats ← Driver.run program (config seconds)
    if seconds.isSome then
      IO.println s!"leannes-hello: {width}x{height} RGB24, pictures sent: {stats.frames}"
    return stats.code
  catch e =>
    IO.eprintln s!"leannes-hello: {e}"
    return 1

end GUI.Hello
