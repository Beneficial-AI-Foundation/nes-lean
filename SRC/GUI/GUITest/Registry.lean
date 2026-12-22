import GUITest.Kit
import GUITest.Hello
import GUITest.Emulator
import GUITest.Audio
import GUITest.Files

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
  Files.title,
  Files.breaking,
  Files.listing,
  Files.keyboard,
  Files.browse,
  Files.cancel,
  Files.stale,
  Files.given,
  Files.dropped,
  Files.refused,
  Files.limit
]

end GUITest
