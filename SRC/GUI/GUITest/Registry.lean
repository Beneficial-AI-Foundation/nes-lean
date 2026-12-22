import GUITest.Kit
import GUITest.Hello
import GUITest.Emulator
import GUITest.Audio
import GUITest.Pad

/-!
# The tests `gui-tests` runs

A new test is a `GUITest.Case` in a file under `GUITest/`, its `import` above, and one line in
`registry`. The runner is `apps/GuiTests.lean`.
-/

namespace GUITest

/-- Every test, in the order it runs. One line per test. -/
def registry : List Case := [
  Hello.picture,
  Hello.headless,
  Emulator.session,
  Audio.closed,
  Audio.tone,
  Audio.pieces,
  Pad.keys,
  Pad.layout,
  Pad.held,
  Pad.tap,
  Pad.release,
  Pad.autoRepeat,
  Pad.opposite,
  Pad.focus,
  Pad.twoKeys,
  Pad.reference
]

end GUITest
