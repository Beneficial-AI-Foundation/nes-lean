import GUITest.Kit
import GUITest.Hello
import GUITest.Emulator
import GUITest.Sound
import GUITest.Pad
import GUITest.Pace
import GUITest.Ownership
import GUITest.Start
import GUITest.Dialog
import GUITest.Files
import GUITest.Shell
import GUITest.Menus
import GUITest.App
import GUITest.Frames
import GUITest.Golden
import GUITest.Main
import GUITest.Mac
import GUITest.Win
import GUITest.Measure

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
  Sound.requests,
  Sound.game,
  Sound.dropped,
  Sound.output,
  Sound.tone,
  Sound.pieces,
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
  Menus.reference,
  Menus.status,
  Menus.conflicts,
  Menus.pointer,
  Menus.keyboard,
  Menus.opened,
  Menus.layout,
  App.endToEnd,
  App.keys,
  App.covered,
  App.refused,
  App.opened,
  App.layout,
  App.menus,
  App.ownership,
  App.noDialog,
  App.chooserKeys,
  Frames.nes15Frames,
  Frames.testProgramFrames,
  Golden.startCase,
  Golden.pausedCase,
  Golden.alertCase,
  Main.options,
  Main.texts,
  Main.icon,
  Main.listing,
  Main.reading,
  Main.selftest,
  Main.sizes,
  Main.mac,
  Dialog.commands,
  Dialog.answers,
  Dialog.programs,
  Mac.menu,
  Mac.choose,
  Mac.shortcut,
  Mac.panel,
  Mac.refused,
  Mac.drop,
  Mac.configured,
  Mac.pace,
  Mac.sharp,
  Mac.ownership,
  Win.tour,
  Win.dialog,
  Measure.options,
  Measure.arithmetic,
  Measure.toolkit,
  Main.links,
  Main.refusedLinks,
  Main.opener
]

end GUITest
