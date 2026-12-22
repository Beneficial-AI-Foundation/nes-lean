import CODE.Play.Core
import GUITest.Kit
import GUI.Hello

/-!
# The emulator session is usable from this package

A cheap check that `CODE.Play.Core`, from the Lake package `nes` in `SRC/LEAN`, is built for and
linked into a program of this package. The tests of the shell itself come later.
-/

namespace GUITest.Emulator

/-- A game file with nothing in the game: the 16-byte iNES header of a cartridge with one
16 KiB program bank and one 8 KiB picture bank on the plainest board (mapper 0), then both
banks as zeros. -/
private def blankGame : ByteArray :=
  ByteArray.mk #[0x4E, 0x45, 0x53, 0x1A, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ++ ByteArray.mk (Array.replicate (16384 + 8192) 0)

/-- `Play.load` refuses an empty file with a message, loads a blank game, and the picture of a
session is 256×240 RGB24 (the size `GUI.Hello` shows) before and after one frame. -/
def session : Case where
  name := "emulator.session"
  run := do
    match Play.load ByteArray.empty with
    | .ok _ => check "an empty file is refused" false
    | .error reason => check "a reason for refusing an empty file" (!reason.isEmpty)
    let s ← get "blank game" (Play.load blankGame)
    let bytes := GUI.Hello.width * GUI.Hello.height * 3
    check s!"a picture of {bytes} bytes at power on, found {s.rgb.size}" (s.rgb.size == bytes)
    let s := Play.frame s 0
    check s!"a picture of {bytes} bytes after one frame, found {s.rgb.size}"
      (s.rgb.size == bytes)

end GUITest.Emulator
