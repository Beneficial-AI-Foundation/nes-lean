import GUI.Main

/-!
# The native menu bar and the open panel of the Mac (GUI_PLAN.md section 4, rows 7 and 10)

`GUI.Main.program` with two services of lean-gtk's AppKit loop around it: the menu bar of macOS, made
from the entries of `GUI.Menus`, and the system's open panel in the place of the file chooser in the
window. `App.update` is not changed: this module decides which messages it gets. It declares no native
function, so the tests run `runOnMac` with a made-up `Main.AppKit`.

## One owner for the shortcuts

lean-gtk shows a shortcut in the native menu as text only, and gives the same table to its own
keyboard routing. `Menus.key` handles the shortcuts already, so each would act twice. The table here
therefore has no shortcuts: they are written in the titles, as `Menus.hint` spells them, and only
`Menus.key` acts. lean-gtk replaces nothing but its shortcut table, so `App.host`'s rule which
controls take the keyboard stays.

## The open panel needs a gesture

lean-gtk opens a panel only with the token of a key or a mouse button, and gives none for a choice in
the native menu. So Cmd+O and the button of the start screen open the panel, and File > Open Game
in the menu opens the chooser in the window. For a key lean-gtk delivers the key first and the token
right after it: `update` notes Cmd+O in the first message and opens the panel in the second.

While the panel is open the game goes on without keys, as behind the chooser (D35), and the menu's
entries are grey.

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

/-! ## The program -/

/-- The app's model, and what is known of the panel. -/
structure Model where
  /-- The window's state. It holds the only reference to the session. -/
  main : Main.Model
  /-- The key that asked for the panel just now. Its gesture is the next message. -/
  asked : Option KeyEvent := none
  /-- The panel is open. -/
  panel : Bool := false

/-- The title of the panel, that of the chooser in the window. -/
def panelTitle : String := "Open a NES Game"

/-- The message for the end of the panel. A chosen file is read like one from the chooser. After
"Cancel" there is nothing to do: `close` closes what is open in the window, and nothing is. If the
panel failed, the chooser in the window takes its place. -/
def panelDone : Mac.Panels.Completion → App.Msg
  | .selected grant => .files (.load (.chosen grant))
  | .cancelled _ => .files .close
  | .failed _ => .files .open

/-- Whether a message is one of `panelDone`. While the panel is open nothing else sends these. -/
def endsPanel : App.Msg → Bool
  | .files (.load (.chosen _)) | .files .close | .files .open => true
  | _ => false

/-- Whether a message comes from the user's hand. Behind the open panel these are dropped. -/
def fromUser : App.Msg → Bool
  | .key .. | .start _ | .menus _ => true
  | _ => false

/-- Whether a key is the shortcut of Open Game, as `App.key` would see it. -/
def asksForGame (covered : Bool) (event : KeyEvent) (m : App.Model) : Bool :=
  Menus.key m.shell.backend m.status (covered || m.covered) m.menus event == some (.choose .openGame)

/-- Open the panel. As when the chooser opens, the pad is released and a file still being read is
forgotten. `start` is the new state of the start screen. -/
def openPanel (start : Start.State) (token : UserActivation) (main : Main.Model) :
    Model × List (Cmd App.Msg Main.Fx) :=
  let ⟨app, waiting, held⟩ := main
  let app := { app with
    start, menus := {}, files := { app.files with reading := none }
    shell := { app.shell with pad := app.shell.pad.releaseAll } }
  ({ main := ⟨app, waiting, held⟩, panel := true }, [.openDialog token ⟨0, .openFile, panelTitle⟩])

/-- One message: that of `p`, except for what opens and closes the panel. The model is taken apart so
that the session keeps its one owner. -/
def update (p : Program Main.Model App.Msg Main.Fx Files.Reply) (msg : App.Msg) (m : Model) :
    Model × List (Cmd App.Msg Main.Fx) :=
  let ⟨main, asked, panel⟩ := m
  let pass := fun (panel : Bool) (main : Main.Model) =>
    let (main, cmds) := p.update msg main
    (({ main, panel } : Model), cmds)
  if panel then
    if fromUser msg then ({ main, panel }, []) else pass (!endsPanel msg) main
  else match msg with
    | .key covered event =>
      if asksForGame covered event main.app then ({ main, asked := some event }, [])
      else pass false main
    | .start (.gesture event token) =>
      if asked.any (event.raw == .key ·) then openPanel main.app.start token main
      else
        let step : Start.State × List (Cmd Unit Unit) × Option Start.Event :=
          Start.update (.gesture event token) main.app.start
        match step with
        | (start, _, some (.openGame token)) => openPanel start token main
        | _ => pass false main
    | _ => pass false main

/-- `p`, which is `Main.program`, with the open panel. -/
def program (p : Program Main.Model App.Msg Main.Fx Files.Reply) :
    Program Model App.Msg Main.Fx Files.Reply where
  init := let (main, cmds) := p.init; ({ main }, cmds)
  update := update p
  scene m := p.scene m.main
  subscriptions m := p.subscriptions m.main
  onEffect := p.onEffect

/-- What `program` asks of lean-gtk's AppKit loop. The model is `none` while a window is closing; it
has no menu then. -/
def services : Mac.Service.Config (Option Model) App.Msg where
  menu := some fun
    | none => MenuCommands.build () []
    | some m => menuTable m.main.app.status (m.main.app.covered || m.panel)
  title := Menus.menuTitle
  panel := some panelDone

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

/-- The answer of a panel as lean-gtk takes it. A path with a name that lean-gtk refuses, such as one with
a line break or a backslash, would end the program there. It becomes the answer "failed". -/
def checkedAnswer (answer : ByteArray) : ByteArray :=
  match Mac.Transfer.decode .default answer with
  | .ok ⟨.panel mode, _, .success path⟩ =>
    if (String.fromUTF8? path).any (Mac.Panels.validPath mode) then answer
    else answer.extract 0 8 ++ ⟨#[4, 0, 0, 0, 0, 0, 0, 0]⟩ ++ answer.extract 16 32
  | _ => answer

/-! ## Running it -/

/-- The height of the screen for `App.Settings.screenHeight`, when the inside of a window can be `usable`
points high. `Shell.startingSize` leaves 140 for the title bar and the desktop's bars, which are already taken
off here. -/
def screenHeight (usable : Nat) : Nat := usable + 140

/-- For each new window: see `Main.restartClock`. A panel closes with its window, and lean-gtk then says
nothing more about it. -/
def moved (m : Model) : Model :=
  let ⟨main, _, _⟩ := m
  { main := Main.restartClock main }

/-- Everything between lean-gtk and AppKit: the clock of `Main.paced`, `checkedAnswer` and `keepMenu`. -/
def adapted (kit : Main.AppKit) : IO Main.AppKit := do
  let kit ← Main.paced kit
  keepMenu { kit with
    transfer := fun op serial expiry data cap =>
      return checkedAnswer (← kit.transfer op serial expiry data cap) }

/-- Run `p`, which is `Main.program`, on the Mac with the menu bar and the panel; see `Main.runMac`. -/
def runOnMac (kit : Main.AppKit) (p : Program Main.Model App.Msg Main.Fx Files.Reply)
    (effect : Main.Fx → IO (Option Files.Reply)) (readBack : Bool := false) :
    IO Mac.Loop.Stats := do
  Main.runMac (← adapted kit) (program p) (Main.windowKey ·.main.app) moved
    (Main.still ·.main.app) App.host effect services readBack

end GUI.Mac
