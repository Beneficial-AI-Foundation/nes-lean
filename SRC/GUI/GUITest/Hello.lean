import GUI.Hello
import GUITest.Kit
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.Hello`: the test picture, and the program on the headless runtime

The headless runtime keeps the whole displayed picture, so the second test compares every pixel
the program presents with the test picture. Neither test opens a display.
-/

namespace GUITest.Hello

open LeanGtk

/-- The three bytes of `GUI.Hello.picture` at column `x`, row `y`. -/
private def pictureAt (x y : Nat) : Option (UInt8 × UInt8 × UInt8) := do
  let i := 3 * (y * GUI.Hello.width + x)
  let p := GUI.Hello.picture
  return (← p[i]?, ← p[i + 1]?, ← p[i + 2]?)

/-- Colours the picture must have at given places (column, row), written out by hand: the four
corners and an edge of the border, the first and last pixel of bars, the ramp, the position
field. -/
private def samples : List ((Nat × Nat) × (UInt8 × UInt8 × UInt8)) :=
  [ ((0, 0), (255, 255, 255)), ((255, 0), (255, 255, 255)), ((0, 239), (255, 255, 255)),
    ((255, 239), (255, 255, 255)), ((128, 0), (255, 255, 255)), ((0, 120), (255, 255, 255)),
    ((1, 1), (192, 192, 192)), ((31, 159), (192, 192, 192)), ((32, 1), (192, 192, 0)),
    ((64, 80), (0, 192, 192)), ((96, 80), (0, 192, 0)), ((128, 80), (192, 0, 192)),
    ((160, 80), (192, 0, 0)), ((192, 80), (0, 0, 192)), ((224, 80), (0, 0, 0)),
    ((254, 159), (0, 0, 0)), ((1, 160), (1, 1, 1)), ((200, 199), (200, 200, 200)),
    ((1, 200), (1, 200, 254)), ((100, 220), (100, 220, 155)), ((254, 238), (254, 238, 1)) ]

/-- A colour as text, for a failure message. -/
private def rgbText : Option (UInt8 × UInt8 × UInt8) → String
  | some (r, g, b) => s!"({r}, {g}, {b})"
  | none => "nothing"

/-- The picture is 256×240 RGB24 and has the documented colour at each sampled place. -/
def picture : Case where
  name := "hello.picture"
  run := do
    check "the picture is 256 by 240" (GUI.Hello.width == 256 && GUI.Hello.height == 240)
    check "184320 bytes of RGB24" (GUI.Hello.picture.size == 256 * 240 * 3)
    for ((x, y), colour) in samples do
      let found := pictureAt x y
      check s!"colour {rgbText colour} at column {x}, row {y}, found {rgbText found}"
        (found == some colour)

/-- What a 256×240 display shows when all of it is the picture: the picture's pixels as opaque
RGBA, the format of lean-gtk's `Surface`. -/
private def expectedSurface : ByteArray := Id.run do
  let p := GUI.Hello.picture
  let mut bytes := ByteArray.emptyWithCapacity (p.size / 3 * 4)
  for i in [:p.size / 3] do
    bytes := (((bytes.push p[3 * i]!).push p[3 * i + 1]!).push p[3 * i + 2]!).push 255
  return bytes

/-- Start the program on the headless runtime with the driver's fonts and a 256×240 window. The
frame it presents is the test picture, pixel for pixel; a close request then ends it with
exit code 0. -/
def headless : Case where
  name := "hello.headless"
  run := do
    let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
    let size : Size := ⟨.ofPx GUI.Hello.width, .ofPx GUI.Hello.height⟩
    let cfg : Runtime.Config Unit .default := {
      context := { fonts, constraints := .tight size }
      target := { w := GUI.Hello.width, h := GUI.Hello.height } }
    let m ← get "start" (Headless.start GUI.Hello.program cfg)
    check "a frame is published at the start" (m.steps.any (·.output.published))
    check "no runtime error at the start" (m.steps.all (·.output.errors.isEmpty))
    check s!"the title is {GUI.Hello.title}, found {m.state.title}"
      (m.state.title == GUI.Hello.title)
    let surface ← get "presented frame" m.surface
    check s!"the frame is 256 by 240, found {surface.w} by {surface.h}"
      (surface.w == 256 && surface.h == 240)
    check "every presented pixel is the test picture's" (surface.bytes == expectedSurface)
    let m ← get "close request"
      (Headless.send GUI.Hello.program m (.native (.window .closeRequested)))
    check "the window is closed after a close request" m.state.closed
    check "the program exits with code 0" (m.steps.any (·.output.exit == some 0))

end GUITest.Hello
