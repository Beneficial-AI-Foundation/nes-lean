import GUI.Files
import GUI.Menus
import GUI.Shell
import GUI.Start
import LeanGtk.App.Host

/-!
# The whole window (GUI_PLAN.md D-c)

`program` is the app: the game screen (`GUI.Shell`), the start screen and the sheets About and Keys
(`GUI.Start`), the file chooser and the box for a refused file (`GUI.Files`), and the menus
(`GUI.Menus`). This module decides who gets a message, a key or the window; what happens then is in
the parts. It is pure. `GUI.Main` runs it on a display and carries out its effects.

## Running it

* `program settings` is the program, `host` its host configuration. Both are needed: with lean-gtk's
  own `interval` frames of the game are dropped, and without `Menus.focusable` the keys Tab
  and Enter open a menu in the middle of a game.
* The first model has no session, so `Runtime.start` is safe: a session comes only from the reply to
  `Files.Fx.read`, and goes from there into the model, which holds the only reference to it.
* A game named on the command line is `Settings.game`. One that the system hands over later ("Open
  With", a file dropped on the icon) is the message `openPath path`.
* A native menu bar (macOS) takes `Menus.table backend model.status (Msg.menus ∘ .choose)`.

## What the effect handler must do

| `Fx` | Do | Answer to the runtime |
|---|---|---|
| `.shell (.pcm samples)` | queue the samples: 44.1 kHz, 16-bit little-endian, mono | `.acknowledge id` |
| `.shell .soundClear` | drop the sound that is queued and not yet played | `.acknowledge id` |
| `.files (.list ticket)` | list one folder, as `Files.Fx.list` says | `.effectDone id (.listed ticket …)` |
| `.files (.read grant)` | read one file, as `Files.Fx.read` says | `.effectDone id (.read grant …)` |
| `.files (.ask number folder)` | open the system's file dialog | `.acknowledge id` |
| `.files (.look number)` | see what has become of it | `.effectDone id (.asked number …)` |

The effects are carried out in the order in which they are given. Every one is answered, or
lean-gtk's places for waiting effects fill up. Without a sound device the first two do nothing but
are answered all the same. The commands `.quit` and `.openURI` go to lean-gtk, not to the handler.

## Keys

A key goes to one place only, the first of these that wants it:

1. an open sheet, the file chooser or the box: Escape closes it, and lean-gtk itself moves the focus
   and presses buttons. No other part sees any key;
2. the menus' shortcuts, among them P and R, and Escape for an open menu;
3. the pad.

lean-gtk delivers the message of a control that a key pressed before the message of the key itself.
So the Enter that presses "Close" would arrive here with the sheet already gone, and be Start in the
game. `Msg.key` therefore says whether something covered the window that was on the screen when the
key was pressed.

## The game behind a sheet or the chooser goes on

As in the Tcl/Tk app: its `tk_messageBox` and `tk_getOpenFile` (on X11, scripts of Tk's library) wait
in Tcl's event loop (`vwait`), which goes on calling the timer of `window.c`: the game runs, with its
sound. They take the keyboard, and the window's `<FocusOut>` releases every button. Here too
the pad is released when something opens, and the game runs on without keys. P before opening the
menu pauses it.
-/

namespace GUI.App

open LeanGtk

/-! ## The model -/

/-- What the program is started with. -/
structure Settings where
  /-- The window system. -/
  backend : Pad.Backend := .x11
  /-- The height of the screen in pixels, which decides the first size. -/
  screenHeight : Nat := 0
  /-- The folder in which the first file chooser starts. -/
  folder : String := "/"
  /-- "Open Game" opens the system's file dialog; without one, or with this off, the chooser in the window. -/
  systemDialog : Bool := false
  /-- Whether there is a sound device. Without one the menu shows Sound off. -/
  soundDevice : Bool := true
  /-- The app's version, for About. -/
  version : String
  /-- A game file to open at once: the command line's argument. -/
  game : Option String := none

/-- The state of the window. -/
structure Model where
  /-- The game, the pad, the sound switch and the size. It holds the only reference to the session. -/
  shell : Shell.Model
  /-- The sheets About and Keys, and the controls of the start screen. -/
  start : Start.State := {}
  /-- The file chooser, the box for a refused file, and the file being read. -/
  files : Files.State := {}
  /-- The open menu. -/
  menus : Menus.State := {}
  /-- See `Settings.soundDevice`. -/
  soundDevice : Bool := true
  /-- See `Settings.version`. -/
  version : String

/-- The file chooser is open. The window has at least size 2 then (D32). -/
def Model.choosing (m : Model) : Bool :=
  match m.files.panel with
  | .choosing _ => true
  | _ => false

/-- A sheet, the file chooser or the box is open and has the keyboard. -/
def Model.covered (m : Model) : Bool := m.start.panel.isSome || m.files.isOpen

/-- The system's file dialog is open. It has the keyboard, but nothing covers the window. -/
def Model.asking (m : Model) : Bool := m.files.asking.isSome

/-- What the menus show. -/
def Model.status (m : Model) : Menus.Status :=
  { loaded := m.shell.loaded, paused := m.shell.paused
    sound := m.shell.sound && m.soundDevice, size := m.shell.size }

/-! ## Messages and effects -/

/-- What the window reacts to. No message holds a session. -/
inductive Msg where
  /-- For the game screen: a frame of the display, a window event. Keys come as `key`. -/
  | shell (msg : Shell.Msg)
  /-- A key; `covered` says that the window on the screen was covered (`Model.covered`). -/
  | key (covered : Bool) (event : KeyEvent)
  /-- For the start screen and the sheets. -/
  | start (msg : Start.Msg)
  /-- For the file chooser and the box, and the replies of the effect handler. -/
  | files (msg : Files.Msg)
  /-- For the menus; `.menus (.choose action)` also for a native menu bar. -/
  | menus (msg : Menus.Msg)

/-- Open the game file at `path`: for the system's open-file event. -/
def openPath (path : String) : Msg := .files (.load (.given path))

/-- What the window asks of the effect handler; the table above says what it must do. -/
inductive Fx where
  /-- Sound. -/
  | shell (fx : Shell.Fx)
  /-- List a folder or read a file. -/
  | files (fx : Files.Fx)
  deriving DecidableEq

/-- What a message leads to. -/
abbrev Next := Model × List (Cmd Msg Fx)

/-! ## Update -/

/-- A frame message: `Shell.frame`, and nothing else in the model changes. The model is taken apart
so that the session keeps its one owner. -/
def frame (now : Instant) (m : Model) : Next :=
  let ⟨shell, start, files, menus, soundDevice, version⟩ := m
  let (shell, fx) := Shell.frame now shell
  (⟨shell, start, files, menus, soundDevice, version⟩, fx.map (.app ∘ .shell))

/-- A message for the game screen. -/
def toShell (msg : Shell.Msg) (m : Model) : Next :=
  let (shell, cmds) := Shell.update .shell msg m.shell
  ({ m with shell }, cmds)

/-- A message for the file part. A game that it loaded starts at once; the session moves from the
outcome into the model. The chooser, the box and a new game take the place of an open sheet. -/
def toFiles (msg : Files.Msg) (m : Model) : Next :=
  let ⟨files, effects, outcome⟩ := Files.update msg m.files
  let asked := effects.map (.app ∘ .files)
  match outcome with
  | .none => ({ m with files, start := if files.isOpen then {} else m.start }, asked)
  | .loaded session title =>
    let (shell, fx) := Shell.start session title m.shell
    ({ m with shell, files, start := {} }, fx.map (.app ∘ .shell) ++ asked)

/-- A message for the start screen and the sheets. -/
def toStart (msg : Start.Msg) (m : Model) : Next :=
  let (start, cmds, event) := Start.update msg m.start
  let m := { m with start }
  match event with
  | none => (m, cmds)
  | some (.openGame _) =>
    let (m, more) := toFiles .open m
    (m, cmds ++ more)

/-- Carry out an entry of the menus. A sheet does not open over the chooser or the box: only a
native menu bar can ask for that. Without a sound device "Sound" stays off, as in the Tcl/Tk
app. -/
def act (action : Menus.Action) (m : Model) : Next :=
  match action with
  | .openGame => toFiles .open m
  | .quit => (m, [.quit])
  | .togglePause => let on := !m.shell.paused; toShell (.pause on) m
  | .reset => toShell .reset m
  | .toggleSound => let on := !m.status.sound; toShell (.sound on) m
  | .size n => toShell (.size n) m
  | .keys => if m.files.isOpen then (m, []) else toStart (.show .keys) m
  | .about => if m.files.isOpen || m.asking then (m, []) else toStart (.show .about) m

/-- A message for the menus. -/
def toMenus (msg : Menus.Msg) (m : Model) : Next :=
  let (menus, action) := Menus.update m.status msg m.menus
  let m := { m with menus }
  match action with
  | none => (m, [])
  | some action => act action m

/-- A key, given to the first that wants it; see the module's text. Escape for a sheet is not
here: it comes to `Start.update` as a gesture. -/
def key (covered : Bool) (event : KeyEvent) (m : Model) : Next :=
  if covered || m.covered then
    match Files.key event m.files with
    | some msg => toFiles msg m
    | none => (m, [])
  else match Menus.key m.shell.backend m.status false m.menus event with
    | some msg => toMenus msg m
    | none => ({ m with shell := Shell.key event m.shell }, [])

/-- Everything but a frame message. When a sheet, the chooser, the box or the system's dialog opens, it takes the
keyboard: the pad is released, and an open menu closes. -/
def handle (msg : Msg) (m : Model) : Next :=
  let before := m.covered || m.asking
  let (m, cmds) := match msg with
    | .shell msg => toShell msg m
    | .key covered event => key covered event m
    | .start msg => toStart msg m
    | .files msg => toFiles msg m
    | .menus msg => toMenus msg m
  if (m.covered || m.asking) && !before then
    ({ m with menus := {}, shell := { m.shell with pad := m.shell.pad.releaseAll } }, cmds)
  else (m, cmds)

/-- One message. -/
def update (msg : Msg) (m : Model) : Next :=
  match msg with
  | .shell (.frame info) => frame info.time m
  | msg => handle msg m

/-- The first model and what to do first. Nothing here holds a session. -/
def init (s : Settings) : Next :=
  let m : Model := {
    shell := .initial s.backend s.screenHeight
    files := { folder := s.folder, system := s.systemDialog }
    soundDevice := s.soundDevice, version := s.version }
  match s.game with
  | none => (m, [])
  | some path => update (openPath path) m

/-! ## The scene and the program -/

/-- What the other parts put around the game screen. From the inside out: the start screen, the
menu bar with its open menu, a sheet, the chooser or the box. A file can be dropped anywhere. -/
def places (m : Model) : Shell.Places Msg :=
  let backend := m.shell.backend
  let size := m.shell.size
  let status := m.status
  let covered := m.covered
  let start := m.start
  let files := m.files
  let menus := m.menus
  let version := m.version
  { start := fun n => View.map .start (Start.screen n start covered)
    barHeight := Menus.barHeight backend
    bar := fun width height main => Menus.view backend width height status menus .menus main covered
    panel := fun window base =>
      Files.view window (Start.withSheet .start start window size version base) files .files
    chooserOpen := m.choosing }

/-- The window: its title, its fixed size and what is in it. -/
def scene (m : Model) : Scene Msg := Shell.scene (places m) m.shell

/-- The size of the window's inside: what `scene` asks for. -/
def windowSize (m : Model) : Size :=
  Shell.windowSize (Shell.shownSize m.shell.size m.choosing) (Menus.barHeight m.shell.backend)

/-- How often the app looks whether the user has finished with the system's file dialog: ten times a second. -/
def lookEvery : Duration := 100000000

/-- Frame messages while `Shell.needsFrames`, keys, window events, the user's gestures, and a look at the
system's file dialog while it is open. -/
def subscriptions (m : Model) : List (LeanGtk.Sub Msg) :=
  let covered := m.covered
  let wrap : Shell.Msg → Msg
    | .key event => .key covered event
    | msg => .shell msg
  Shell.subscriptions wrap m.shell ++ Start.subscriptions .start ++
    if m.asking then [.every lookEvery (.files .look)] else []

/-- LeanNES. Run it with `host`. -/
def program (s : Settings) : Program Model Msg Fx Files.Reply where
  init := init s
  update := update
  scene := scene
  subscriptions := subscriptions
  onEffect _ reply := some (.files (.reply reply))

/-- The host configuration that `program` needs: a frame message for every frame of the game, and
no keyboard focus on the menus. -/
def host {lim : Limits} : Host.Config Msg lim :=
  { interval := Pace.period, routing := { focusable := Menus.focusable } }

end GUI.App
