import LeanGtk.Driver.Run
import LeanGtk.Widgets.PixelView

/-!
# `leannes-hello`: one window with a fixed test picture

The smallest program on lean-gtk that does what the emulator window needs first: it hands a
256×240 RGB24 buffer (the format of `Play.Session.rgb`) to a `PixelView` and shows it through
lean-gtk's driver. It does not use the emulator. `GUITest.Hello` runs the same program on the
headless runtime.

`LeanGtk.Driver.run` is lean-gtk's X11 client, the entry point its own demos use on every
platform. A native macOS window is a different entry point, `LeanGtk.Driver.Mac.run`, which
lean-gtk's `scripts/macos-lean.sh` links outside Lake; this program does not use it.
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

/-- What `--help` prints, and what a wrong argument gets. -/
private def usage : String :=
  "usage: leannes-hello [--seconds N]\n\
   Shows a 256x240 test picture in a window until the window is closed,\n\
   or for N seconds (1 to 3600) after the picture is first shown."

/-- Run the program on the display named by `DISPLAY`. Returns the exit code: the driver's (0
after a normal close), 1 when the display cannot be used, 2 for arguments it does not
understand. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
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
