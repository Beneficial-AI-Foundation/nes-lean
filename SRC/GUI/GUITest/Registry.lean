import GUITest.Kit
import GUITest.Hello
import GUITest.Emulator
import GUITest.Audio
import GUITest.Pace
import GUITest.Ownership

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
  Pace.rate,
  Pace.fraction,
  Pace.capped,
  Pace.anchor,
  Pace.backwards,
  Pace.byHand,
  Pace.sound,
  Ownership.sharing
]

end GUITest
