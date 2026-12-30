import GUI.Main

/-!
# The native menu bar of the Mac (GUI_PLAN.md section 4, row 10)

The menu bar of macOS, made from the entries of `GUI.Menus`, around `GUI.Main.program`. This module
declares no native function, so the tests run `runOnMac` with a made-up `Main.AppKit`.

## One owner for the shortcuts

lean-gtk shows a shortcut in the native menu as text only, and gives the same table to its own
keyboard routing. `Menus.key` handles the shortcuts already, so each would act twice. The table here
therefore has no shortcuts: they are written in the titles, as `Menus.hint` spells them, and only
`Menus.key` acts. lean-gtk replaces nothing but its shortcut table, so `App.host`'s rule which
controls take the keyboard stays.

## The open panel

Cmd+O, the button of the start screen and File > Open Game are one request of the app, `Files.Fx.ask`, which
`GUI.MacRun` answers with AppKit's open panel. lean-gtk has a panel too, but opens it only for a key or a
mouse button and not for a choice in the menu, so it is not used. While the panel is open the game goes on
without keys, as behind the chooser (D35), and the menu's entries are grey.

## The application menu

lean-gtk makes it: About, Hide and Quit. Its About sends the app's own message, and Quit closes the window as
the red button does.
-/

namespace GUI.Mac

open LeanGtk

/-! ## The menu bar -/

/-- The native menu. While something covers the window every entry is grey, as the bar on X11 is. -/
def menuTable (status : Menus.Status) (covered : Bool) : MenuCommands.Table App.Msg :=
  MenuCommands.build status <|
    (Menus.commands .mac status (App.Msg.menus ∘ .choose)).map fun c => { c with
      title := match c.shortcut with
        | none => c.title
        | some chord => s!"{c.title}   {Menus.hint chord}"
      shortcut := none
      enabled := fun status => !covered && c.enabled status }

/-- What the app asks of lean-gtk's AppKit loop. The model is `none` while a window is closing; it
has no menu then. -/
def services : Mac.Service.Config (Option Main.Model) App.Msg where
  menu := some fun
    | none => MenuCommands.build () []
    | some m => menuTable m.app.status (m.app.covered || m.app.asking)
  title := Menus.menuTitle
  about := some (.menus (.choose .about))

/-! ## Running it -/

/-- The height of the screen for `App.Settings.screenHeight`, when the inside of a window can be `usable`
points high. `Shell.startingSize` leaves 140 for the title bar and the desktop's bars, which are already taken
off here. -/
def screenHeight (usable : Nat) : Nat := usable + 140

/-- Run `p`, which is `Main.program`, on the Mac with the menu bar; see `Main.runMac`. -/
def runOnMac (kit : Main.AppKit) (p : Program Main.Model App.Msg Main.Fx Files.Reply)
    (effect : Main.Fx → IO (Option Files.Reply)) (readBack : Bool := false) :
    IO Mac.Loop.Stats :=
  Main.runMac kit p (Main.windowKey ·.app) Main.restartClock
    (Main.still ·.app) App.host effect services readBack

end GUI.Mac
