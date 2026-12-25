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

## A choice in the menu while a game runs

lean-gtk makes a new menu for every picture, sixty in a second, and drops a choice from any menu but
the latest. The user would choose from a menu that is long out of date. `keepMenu` sits between
lean-gtk and AppKit and puts this right without touching either; see there.
-/

namespace GUI.Mac

open LeanGtk

/-! ## The menu bar -/

/-- The native menu. While something covers the window every entry is grey, as the bar on X11 is.
The same row always has the same message, whatever the status; `keepMenu` relies on it. -/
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

/-! ## Between lean-gtk and AppKit -/

/-- What `keepMenu` remembers. -/
structure Kept where
  /-- The rows of the menu that AppKit shows. -/
  rows : Mac.Service.Rows := #[]
  /-- lean-gtk's number for that menu; 0 without one. -/
  shown : UInt64 := 0
  /-- lean-gtk's number for its latest menu, which has the same rows. -/
  latest : UInt64 := 0
  /-- The last reading of the clock. -/
  time : Nat := 0
  /-- The clock stands still. -/
  still : Bool := false
  /-- A choice that waits. -/
  choice : Option ByteArray := none

/-- Whether an input record is a choice in the menu: tag 17 of lean-gtk's `lgtk_appkit.h`. -/
def isChoice (record : ByteArray) : Bool :=
  record.size == 128 && record.extract 0 4 == ⟨#[17, 0, 0, 0]⟩

/-- A menu's number as eight bytes, the lowest first. -/
def numberBytes (number : UInt64) : ByteArray :=
  ⟨(Array.range 8).map fun i => (number >>> (8 * i).toUInt64).toUInt8⟩

/-- A choice from the menu that is shown, as one from lean-gtk's latest menu. A choice from an older
menu stays as it is, and lean-gtk drops it. -/
def Kept.renumber (k : Kept) (record : ByteArray) : ByteArray :=
  if record.extract 8 16 == numberBytes k.shown then
    record.extract 0 8 ++ numberBytes k.latest ++ record.extract 16 128
  else record

/-- Make a choice in the native menu count, also while a game runs. lean-gtk numbers its menus, makes a
new one for every picture, and drops a choice that has not the latest number.

* A menu with the same rows as the shown one is not given to AppKit: the shown one stays, also while
  the user has it open. A choice from it gets the latest number. A choice from a menu whose rows have
  changed since is still dropped, as lean-gtk wants it. Equal rows must mean equal messages, as in
  `menuTable`.
* lean-gtk looks at the clock before it looks at the choice, and a picture that is due then makes a
  new menu. So the clock stands still from the choice until it is handed over, and that is only when
  lean-gtk is ready to wait (`ms` is not 0), that is when nothing is due. This takes the time of one
  picture at most. -/
def keepMenu (kit : Main.AppKit) : IO Main.AppKit := do
  let kept : IO.Ref Kept ← IO.mkRef {}
  return { kit with
    now := do
      let k ← kept.get
      if k.still then
        kept.set { k with still := k.choice.isSome }
        return k.time
      let time ← kit.now
      kept.set { k with time }
      return time
    openWindow := fun w h title => do
      kept.set {}
      kit.openWindow w h title
    service := fun number rows => do
      let k ← kept.get
      -- Number 0 asks for something else than a menu.
      if number != 0 && k.shown != 0 && rows == k.rows then kept.set { k with latest := number }
      else
        kit.service number rows
        if number != 0 then kept.set { k with rows, shown := number, latest := number }
    next := fun ms => do
      let k ← kept.get
      let record ← match k.choice with
        | some choice => pure (some choice)
        | none => kit.next ms
      let some record := record | return none
      if !isChoice record then return some record
      kept.set { k with still := true, choice := if ms == 0 then some record else none }
      return if ms == 0 then none else some (k.renumber record) }

/-! ## Running it -/

/-- The height of the screen for `App.Settings.screenHeight`, when the inside of a window can be `usable`
points high. `Shell.startingSize` leaves 140 for the title bar and the desktop's bars, which are already taken
off here. -/
def screenHeight (usable : Nat) : Nat := usable + 140

/-- Run `p`, which is `Main.program`, on the Mac with the menu bar; see `Main.runMac`. -/
def runOnMac (kit : Main.AppKit) (p : Program Main.Model App.Msg Main.Fx Files.Reply)
    (effect : Main.Fx → IO (Option Files.Reply)) (readBack : Bool := false) :
    IO Mac.Loop.Stats := do
  Main.runMac (← keepMenu kit) p (Main.windowKey ·.app) Main.restartClock
    (Main.still ·.app) App.host effect services readBack

end GUI.Mac
