import GUITest.Frames
import LeanGtk.Graphics.Png.Decode

/-!
# Golden pictures

Three pictures of the whole window at size 1, with the menu bar, are kept as PNG files in
`GUITest/golden/` and compared pixel by pixel with what the app draws now: the start screen, the
"Paused" box over the release test program (which is not a game: no game's graphics are kept), and the
box for a refused file.

After a wanted change, in `SRC/GUI`:

    lake exe gui-tests --update-golden

writes the three files anew. Look at them before you commit them.
-/

namespace GUITest.Golden

open LeanGtk GUI GUITest.App

/-- The folder of the files. -/
def folder : IO System.FilePath := do
  return (← Frames.repository) / "SRC" / "GUI" / "GUITest" / "golden"

/-- The start screen. -/
def startScreen : IO Surface := do get "surface" (← launch).machine.surface

/-- The release test program, paused after ten frames. -/
def paused : IO Surface := do
  let r ← launch { settings with game := some "/x/test-program.nes" }
    fun _ => .ok Frames.testProgram
  let r ← tap (← play r 0 10) (.character 'p')
  check "\"Paused\" is shown" (← shows r "Paused")
  get "surface" r.machine.surface

/-- The box for a file that is not a game, over the start screen. -/
def alert : IO Surface := do
  let r ← tell (← launch) (App.openPath "/games/bad.nes")
  check "the box is open" (← shows r "This file cannot be played.")
  get "surface" r.machine.surface

/-- The pictures, by the names of their files. -/
def pictures : List (String × IO Surface) :=
  [("start.png", startScreen), ("paused.png", paused), ("alert.png", alert)]

/-- `gui-tests --update-golden`: draw the pictures and write their files. -/
def updateAll : IO UInt32 := do
  let folder ← folder
  IO.FS.createDirAll folder
  for (name, draw) in pictures do
    IO.FS.writeBinFile (folder / name) (← get "encode" (Png.encode (← draw)))
    IO.println s!"wrote {folder / name}"
  return 0

/-- Where two pictures first differ, row by row from the top; `none` if they are the same. -/
def difference (wanted found : Surface) : Option String := Id.run do
  if wanted.w != found.w || wanted.h != found.h then
    return s!"the size is {found.w} by {found.h} and not {wanted.w} by {wanted.h}"
  if wanted.bytes == found.bytes then return none
  let pixel := fun (s : Surface) (i : Nat) => (List.range 4).map fun k => s.bytes[4 * i + k]!
  let mut count := 0
  let mut first := none
  for i in [0:wanted.w * wanted.h] do
    if pixel wanted i != pixel found i then
      count := count + 1
      if first.isNone then first := some i
  let i := first.getD 0
  return s!"{count} pixels differ, the first at x = {i % wanted.w}, y = {i / wanted.w}: \
    RGBA {pixel found i} and not {pixel wanted i}"

/-- Compare a picture with its file. If it is another one, write it to a new temporary folder and
fail with the place of the first difference and the folder. -/
def compare (name : String) (draw : IO Surface) : IO Unit := do
  let path := (← folder) / name
  let found ← draw
  let problem ← try
      let wanted ← get "decode" (Png.decode .default (← IO.FS.readBinFile path))
      pure (difference wanted found)
    catch e => pure (some s!"the file cannot be read: {e}")
  if let some problem := problem then
    let actual := (← IO.FS.createTempDir) / name
    IO.FS.writeBinFile actual (← get "encode" (Png.encode found))
    throw (IO.userError s!"not the picture of {path}: {problem}. The picture drawn now is {actual}. \
      If it is right: gui-tests --update-golden")

/-- Row 6: the start screen looks as it did. -/
def startCase : Case := ⟨"golden.start", compare "start.png" startScreen⟩

/-- Row 5: the "Paused" box looks as it did. -/
def pausedCase : Case := ⟨"golden.paused", compare "paused.png" paused⟩

/-- Row 8: the box for a refused file looks as it did. -/
def alertCase : Case := ⟨"golden.alert", compare "alert.png" alert⟩

end GUITest.Golden
