import GUITest.Kit
import GUITest.Hello
import GUITest.Emulator
import GUITest.Audio
import GUITest.Pad
import GUITest.Pace
import GUITest.Ownership
import GUITest.Start
import GUITest.Files
import GUITest.Shell
import GUITest.Menus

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
  Pad.reference,
  Pace.rate,
  Pace.fraction,
  Pace.capped,
  Pace.anchor,
  Pace.backwards,
  Pace.byHand,
  Pace.sound,
  Ownership.sharing,
  Start.links,
  Start.keyboard,
  Start.openGame,
  Start.stale,
  Start.texts,
  Start.layout,
  Start.aboutOpens,
  Start.aboutLink,
  Start.aboutLayout,
  Start.keysOpens,
  Start.keysLayout,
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
  Files.limit,
  Shell.size,
  Shell.window,
  Shell.byHand,
  Shell.pause,
  Shell.reset,
  Shell.newGame,
  Shell.sound,
  Shell.focus,
  Shell.picture,
  Shell.pausedBox,
  Shell.ownership,
  Menus.reference,
  Menus.status,
  Menus.conflicts,
  Menus.pointer,
  Menus.keyboard,
  Menus.opened,
  Menus.layout
]

end GUITest
