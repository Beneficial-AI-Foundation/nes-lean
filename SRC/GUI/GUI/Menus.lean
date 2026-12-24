import GUI.Pad
import GUI.Start
import LeanGtk.App.MenuCommands
import LeanGtk.View.Map
import LeanGtk.Widgets.Divider

/-!
# The menus File, Game, View and Help

Row 10 of `GUI_PLAN.md` section 4: the menus and shortcuts at the end of `SRC/NATIVE/window.tcl`.
One list, `entries`, is the source of everything here: the menu bar drawn in the window
(`view`), the keyboard (`key`), and lean-gtk's `MenuCommands` table (`table`), which the native
menu bar of macOS takes.

## How the shell embeds it

* The model holds a `State` (which menu is open, nothing else); a message wraps `Msg`.
* A `Status` is made from the model whenever it is needed. It is never stored.
* `view backend size status state wrap content` puts the bar above the picture and the open menu
  over it. The window is `barHeight backend` higher than the picture. A sheet or the file
  chooser goes over the result, so that it covers the bar too.
* `.rawKeys`: `key backend status covered state event`; if that gives a message, it is for
  `update`, otherwise the key is for the pad. No key is for both.
* `update status msg state` gives the new state and the `Action` to carry out, if any.
* The host's configuration has `routing := { focusable := Menus.focusable }`. **This is needed**:
  Tab is Select and Enter is Start, and without it Tab moves lean-gtk's keyboard focus to "File"
  and Enter opens that menu in the middle of a game.

## Who sees to what

* P and R with Ctrl, Cmd or Alt held do nothing, and a held key acts once: lean-gtk's shortcut
  table compares all modifiers and ignores repeats. Shift alone does not matter, because the
  right Shift key is Select and may be down (`Entry.anyShift`).
* No shortcut while a sheet or the file chooser has the keyboard: the `covered` argument of
  `key`. Only the shell knows what is open.
* Opening a menu does not touch the game, which goes on; the pad's keys still reach it.

lean-gtk's `MenuCommands.Table.install` is not used: a `Program` cannot change the host's
shortcut table, so an installed one would keep the state in which the window opened.
-/

namespace GUI.Menus

open LeanGtk

/-! ## The entries -/

/-- What a menu entry or a shortcut asks for. -/
inductive Action where
  /-- Show the file chooser. -/
  | openGame
  /-- Close the window. -/
  | quit
  /-- Pause, or go on. -/
  | togglePause
  /-- Press the console's reset button. -/
  | reset
  /-- Turn the sound on or off. -/
  | toggleSound
  /-- Show the picture `n` times as large. -/
  | size (n : Nat)
  /-- Show the sheet about the keys. -/
  | keys
  /-- Show the sheet about the app. -/
  | about
  deriving DecidableEq, Repr

/-- What the menus show of the app's state. -/
structure Status where
  /-- A game is loaded. -/
  loaded : Bool := false
  /-- The game is paused. -/
  paused : Bool := false
  /-- Sound is on. As in the Tcl/Tk app this is `false` when there is no sound device. -/
  sound : Bool := true
  /-- The chosen size, 1 to 4. -/
  size : Nat := 1
  deriving DecidableEq, Repr

/-- The menus. `app` is the application menu, on macOS only. -/
inductive Menu where
  | app | file | game | view | help
  deriving DecidableEq, Repr

/-- The key of a menu in lean-gtk's tables. -/
def Menu.key : Menu → String
  | .app => "app" | .file => "file" | .game => "game" | .view => "view" | .help => "help"

/-- The heading of a menu. -/
def Menu.title : Menu → String
  | .app => "LeanNES" | .file => "File" | .game => "Game" | .view => "View" | .help => "Help"

/-- The menus of a platform, in order. -/
def menus (backend : Pad.Backend) : List Menu :=
  (if backend == .mac then [.app] else []) ++ [.file, .game, .view, .help]

/-- The mark before an entry's title. -/
inductive Mark where
  /-- An entry that is never marked. -/
  | none
  /-- One that is on or off. -/
  | check (on : Bool)
  /-- One of several of which one is chosen. -/
  | radio (on : Bool)
  deriving DecidableEq, Repr

/-- The character of a mark. The bundled font has both. -/
def Mark.text : Mark → String
  | .check true => "✓"
  | .radio true => "•"
  | _ => ""

/-- One entry of a menu. -/
structure Entry where
  /-- The menu it is in. -/
  menu : Menu
  /-- Its name in lean-gtk's tables, unique in all menus. -/
  key : String
  /-- What it is called. -/
  title : String
  /-- What it does. -/
  action : Action
  /-- Its shortcut. -/
  shortcut : Option Shortcut.Chord := none
  /-- The shortcut also works with Shift held. -/
  anyShift : Bool := true
  /-- Its mark. -/
  mark : Mark := .none
  /-- A line is drawn above it. -/
  separated : Bool := false

/-- Whether an action can be asked for now. Sound can be without a game, as in the Tcl/Tk app. -/
def Action.enabled (status : Status) : Action → Bool
  | .togglePause | .reset => status.loaded
  | _ => true

/-- Every entry of every menu, in order. On macOS the modifier is Cmd, "About LeanNES" is in the
application menu and has no shortcut, and File has no "Quit". -/
def entries (backend : Pad.Backend) (status : Status) : List Entry :=
  let mac := backend == .mac
  let withModifier (c : Char) : Option Shortcut.Chord :=
    some { key := .character c, control := !mac, «meta» := mac }
  let letter (c : Char) : Option Shortcut.Chord := some { key := .character c }
  let about : Entry :=
    { menu := if mac then .app else .help, key := "about", title := "About LeanNES",
      action := .about, shortcut := if mac then none else some { key := .function 1 } }
  (if mac then [about] else []) ++
  [{ menu := .file, key := "open", title := "Open Game…", action := .openGame,
     shortcut := withModifier 'o' }] ++
  (if mac then [] else
    [{ menu := .file, key := "quit", title := "Quit", action := .quit,
       shortcut := withModifier 'q', anyShift := false, separated := true }]) ++
  [{ menu := .game, key := "pause", title := "Pause", action := .togglePause,
     shortcut := letter 'p', mark := .check status.paused },
   { menu := .game, key := "reset", title := "Reset", action := .reset, shortcut := letter 'r' },
   { menu := .game, key := "sound", title := "Sound", action := .toggleSound,
     mark := .check status.sound, separated := true }] ++
  [1, 2, 3, 4].map (fun n =>
    { menu := .view, key := s!"size{n}", title := s!"Size {n}×", action := .size n,
      mark := .radio (status.size == n) }) ++
  [{ menu := .help, key := "keys", title := "Keys", action := .keys }] ++
  (if mac then [] else [about])

/-- A shortcut as the menus show it: "Ctrl+O", "Cmd+O", "P". -/
def hint (chord : Shortcut.Chord) : String :=
  (if chord.meta then "Cmd+" else "") ++ LeanGtk.Menu.hint { chord with «meta» := false }

/-! ## lean-gtk's tables -/

/-- The entries as commands of lean-gtk. Its menu rows cannot carry a mark or a line, so the mark
is part of the title here ("✓ Pause") and the lines are missing. -/
def commands {μ : Type} (backend : Pad.Backend) (status : Status) (send : Action → μ) :
    List (MenuCommands.Command Status μ) :=
  (entries backend status).map fun e =>
    { group := e.menu.key, key := e.key
      title := if e.mark.text.isEmpty then e.title else s!"{e.mark.text} {e.title}"
      message := send e.action, enabled := (e.action.enabled ·), shortcut := e.shortcut }

/-- The table for a native menu bar (`LeanGtk.Mac.Service.Config.menu`), with `menuTitle` as the
headings of its groups. -/
def table {μ : Type} (backend : Pad.Backend) (status : Status) (send : Action → μ) :
    MenuCommands.Table μ :=
  MenuCommands.build status (commands backend status send)

/-- The heading of a group of `table`. -/
def menuTitle (key : String) : String :=
  (([.app, .file, .game, .view, .help] : List Menu).find? (·.key == key)).elim key Menu.title

/-- The shortcuts: those of `table`, and again with Shift where that is allowed. -/
def shortcuts (backend : Pad.Backend) (status : Status) : Shortcut.Table Action :=
  let shown := (table backend status id).shortcuts.bindings
  let shifted := (entries backend status).filterMap fun e => do
    guard e.anyShift
    return { chord := { ← e.shortcut with shift := true }, message := e.action
             enabled := e.action.enabled status }
  Shortcut.build (shown ++ shifted)

/-! ## State, messages, update -/

/-- Which menu is open. This is all that the shell keeps for the menus. -/
structure State where
  opened : Option Menu := none
  deriving DecidableEq, Repr

/-- The messages of the menus. -/
inductive Msg where
  /-- Open this menu instead of the open one, or close it. -/
  | «show» (menu : Option Menu)
  /-- An entry was chosen, or its shortcut pressed. -/
  | choose (action : Action)
  deriving DecidableEq, Repr

/-- The new state, and what the shell must do. Choosing closes the menu. An action that the
present status does not allow is dropped: the message may be older than the status. -/
def update (status : Status) (msg : Msg) (_ : State) : State × Option Action :=
  match msg with
  | .show menu => ({ opened := menu }, none)
  | .choose action => ({}, if action.enabled status then some action else none)

/-- What a key does: a shortcut chooses its entry, and Escape closes an open menu. `covered` says
that a sheet or the file chooser has the keyboard; then no key is for the menus. -/
def key (backend : Pad.Backend) (status : Status) (covered : Bool) (s : State)
    (event : KeyEvent) : Option Msg :=
  if covered || event.composition != .plain then none
  else if s.opened.isSome && event.down && !event.repeat && event.logical == .escape then
    some (.show none)
  else (Shortcut.resolve (shortcuts backend status) [.window] event).map (.choose ·.message)

/-! ## View -/

/-- The height of the menus' text, in pixels. It does not follow the desktop's text scale, because
the window has a fixed size. -/
def textHeight : Nat := 13

/-- The height of the bar and of an entry: the least that lean-gtk gives a button, which is also
enough for text of `textHeight`. -/
def rowHeight : Nat := 24

/-- How much higher than the picture the window is. On macOS the bar is not in the window. -/
def barHeight (backend : Pad.Backend) : Nat := if backend == .mac then 0 else rowHeight

/-- The width of a heading in the bar. -/
def headingWidth : Menu → Nat
  | .app => 72 | .file => 40 | .game => 54 | .view => 48 | .help => 46

/-- The width of an open menu, its frame included. -/
def menuWidth : Menu → Nat
  | .app => 150 | .file => 168 | .game => 110 | .view => 92 | .help => 160

/-- The height of the line above a separated entry, with the space around it. -/
def separatorHeight : Nat := 7

/-- The height of an open menu, its frame included. -/
def menuHeight (rows : List Entry) : Nat :=
  2 + (rows.map fun e => rowHeight + if e.separated then separatorHeight else 0).sum

/-- The left edge of an open menu: that of its heading, or further left where the window ends. -/
def menuLeft (backend : Pad.Backend) (windowWidth : Nat) (menu : Menu) : Nat :=
  let before := (menus backend).takeWhile (· != menu)
  min (before.map headingWidth).sum (windowWidth - menuWidth menu)

/-- The kind of the invisible node that closes an open menu when it is clicked. -/
def backdropKind : NodeKind := .custom "Menus.backdrop"

/-- What can have the keyboard focus: everything as usual, but nothing of the menus. For
`Host.Config.routing.focusable`; see the module's text. -/
def focusable {μ : Type} (node : Retained μ) : Bool :=
  Focus.defaultFocusable node && node.props.accessibilityRole != some .menuItem &&
    node.kind != backdropKind

/-- A view made exactly `width` by `height` pixels. lean-gtk's `frame` leaves a button at the size
of its label and centres it; the cell of a grid gives its child the whole size. -/
def filled {μ : Type} (width height : Nat) (v : View μ) : View μ :=
  Grid v (some {
    columns := #[.fixed (.ofPx width)], rows := #[.fixed (.ofPx height)], cells := #[⟨0, 0, 1, 1⟩]
    valid := by simp [GridCell.Valid], apart := by simp })

/-- One entry of an open menu: mark, title and shortcut in a row, over a button without a text of
its own. An entry that is not enabled has no button and is grey. -/
def entryView (status : Status) (width : Nat) (e : Entry) : View Msg :=
  let enabled := e.action.enabled status
  let ink : ColorToken := if enabled then .primary else .secondary
  let shortcut := (e.shortcut.map hint).getD ""
  let checked := match e.mark with
    | .none => none
    | .check on | .radio on => some on
  let target : Node Msg :=
    { kind := if enabled then .button else .text
      props := {
        buttonStyle := some .plain, disabled := !enabled, checked
        accessibilityLabel := some e.title, accessibilityRole := some .menuItem
        accessibilityValue := if shortcut.isEmpty then none else some shortcut }
      handlers := { onTap := if enabled then some (.choose e.action) else none } }
  let words : View Msg := (HStack (spacing := 0) do
      (Text e.mark.text).frame (width := some 16)
      Text e.title
      Spacer
      Text shortcut).insets { leading := 4, trailing := 10 }
    |>.frame (width := some (.ofPx width)) (height := some (.ofPx rowHeight))
    |>.foreground ink
  ((filled width rowHeight (ViewM.emit target)).overlay words).id e.key

/-- An open menu, with a line around it. -/
def menuView (backend : Pad.Backend) (status : Status) (menu : Menu) : View Msg :=
  let rows := (entries backend status).filter (·.menu == menu)
  let inner := menuWidth menu - 2
  let list : View Msg := VStack (spacing := 0) do
    for e in rows do
      if e.separated then
        (Divider (length := some (.ofPx (inner - 12)))).foreground .boundary
          |>.frame (width := some (.ofPx inner)) (height := some (.ofPx separatorHeight))
      entryView status inner e
  Start.sized ((list.background .surface).padding 1 |>.background .boundary) textHeight

/-- The bar: lean-gtk's headings, each with its fixed width. While something covers the window they
are plain grey text: lean-gtk draws a disabled heading as a box. -/
def barView (backend : Pad.Backend) (status : Status) (windowWidth : Nat) (s : State)
    (covered : Bool := false) : View Msg :=
  let opened : Binding (Option String) Msg :=
    ⟨s.opened.map Menu.key, fun key => .show ((menus backend).find? (some ·.key == key))⟩
  let groups := (table backend status Msg.choose).groups menuTitle
  let headings : View Msg := HStack (spacing := 0) do
    for (menu, group) in (menus backend).zip groups do
      filled (headingWidth menu) rowHeight (if covered
        then ((Text menu.title).frame (width := some (.ofPx (headingWidth menu)))
          (height := some (.ofPx rowHeight))).foreground .secondary
        else (ViewM.emit (MenuBar.heading opened group)).foreground .primary)
  let named := headings.mapNodes fun n => { n with props := { n.props with
    accessibilityRole := some .menu, accessibilityLabel := some "Menu bar" } }
  Start.sized (named.frame (width := some (.ofPx windowWidth)) (height := some (.ofPx rowHeight))
    (alignment := { horizontal := .leading }) |>.background .surface) textHeight

/-- `content`, a view of `width` by `height` pixels, with the bar above it and the open menu over
it: together `barHeight backend` higher. While a menu is open, a click beside it or on a grey entry
closes it and does nothing else. Every menu fits the window of size 1; one that did not would be
cut off at the bottom, for a menu does not scroll. On macOS this is `content` alone. `covered` says
that a sheet or the file chooser will be put over the result. -/
def view {μ : Type} (backend : Pad.Backend) (width height : Nat) (status : Status) (s : State)
    (wrap : Msg → μ) (content : View μ) (covered : Bool := false) : View μ :=
  if backend == .mac then content else
  let bar := barHeight backend
  ZStack (alignment := { horizontal := .leading, vertical := .top }) do
    (content.frame (width := some (.ofPx width)) (height := some (.ofPx height))).insets
      { top := .ofPx bar }
    if s.opened.isSome then
      (filled width (height + bar) (ViewM.emit {
          kind := backdropKind
          props := { accessibilityLabel := some "Close the menu" }
          handlers := { onTap := some (wrap (.show none)) } })).id "backdrop"
    ((View.map wrap (barView backend status width s covered)).insets { bottom := .ofPx height }).id "bar"
    if let some menu := s.opened then
      ((View.map wrap (menuView backend status menu)).insets
        { top := .ofPx bar, leading := .ofPx (menuLeft backend width menu) }).id "menu"

end GUI.Menus
