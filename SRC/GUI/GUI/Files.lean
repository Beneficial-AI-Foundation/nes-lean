import CODE.Play.Core
import LeanGtk.App.Fs
import LeanGtk.App.Program
import LeanGtk.View.DragDrop
import LeanGtk.Widgets.Alert

/-!
# Opening a game file

Rows 7 to 9 of `GUI_PLAN.md` section 4: the file chooser in the window, a file dropped on the
window, the limit of 16 MiB, the box "This file cannot be played." and the window's title.

This is one part of the window, with its own `State`, `Msg`, `update` and `view`. It touches no
file: what it needs from the outside is an effect value (`Fx`), and the answer comes back as a
`Reply`.

## How the shell embeds it

* The shell's model holds a `State`, its messages wrap `Msg`, its effects wrap `Fx`, and its
  `onEffect` turns a `Reply` into `Msg.reply`.
* It sends `Msg.open` for File > Open Game and for the button of the start screen, and
  `Msg.load (.given path)` for a file named on the command line or handed over by the system.
* `update` returns a `Step`: the new state, the effects to issue, and an `Outcome`. With
  `Outcome.loaded session title` the shell moves the session into its model, clears the sound and
  shows the title. With `Outcome.none` the running game goes on.
* `view window base state send` puts the chooser or the box over `base` and accepts dropped files.
* While `State.isOpen` holds, the shell gives key events to `key` and none to the pad.

The `Play.Session` is only ever in the `Outcome`. It is never in the state, a message or an
effect, so the shell can be its one owner.

Whatever was asked for last wins: opening the chooser forgets a file still being read, and
loading a file closes the chooser and the box.
-/

namespace GUI.Files

open LeanGtk

/-! ## Names and the title -/

/-- The largest game file: 16 MiB, as in the Tcl/Tk app (`MAX_GAME_BYTES` in `window.c`). -/
def maxBytes : Nat := 16 * 1024 * 1024

/-- Why a longer file is refused, in the words of `window.c`. -/
def tooLarge : String := "the file is too large for a NES game"

/-- The most characters of a file name in the title and in the box. -/
def nameLength : Nat := 60

/-- The most characters of a reason in the box. -/
def reasonLength : Nat := 160

/-- Whether a character of an untrusted text may be shown. Not shown: control characters, line and
paragraph separators, everything that changes the direction of text, other characters without
a shape of their own (zero width space, soft hyphen, tags), and noncharacters at U+FFFE. -/
def printable (c : Char) : Bool :=
  let n := c.toNat
  let within := fun (low high : Nat) => low ≤ n && n ≤ high
  !(n < 0x20 || within 0x7F 0x9F || n == 0xAD || n == 0x61C || n == 0x180E || n == 0x200B ||
    within 0x200E 0x200F || within 0x2028 0x202E || within 0x2060 0x206F || n == 0xFEFF ||
    within 0xFFF0 0xFFFB || within 0xFFFE 0xFFFF || within 0xE0000 0xE0FFF)

/-- An untrusted text made fit to show: without the characters that are not `printable` and
without space at the ends, and at most `length` characters, the last one "…" when it was cut. -/
def clean (length : Nat) (text : String) : String :=
  let kept := (String.ofList (text.toList.filter printable)).trimAscii.toString
  if kept.length ≤ length then kept else (kept.take (length - 1)).toString ++ "…"

/-- The last part of a path: what follows the last `/`, or on Windows the last `/` or `\`. -/
def fileName (path : String) : String :=
  let separator := fun c => c == '/' || (System.Platform.isWindows && c == '\\')
  String.ofList (path.toList.reverse.takeWhile (!separator ·)).reverse

/-- The folder of a file: its path without `fileName` and the separator before that. -/
def folderOf (path : String) : String :=
  let folder := (path.dropEnd ((fileName path).length + 1)).toString
  if folder.isEmpty then "/" else folder

/-- A file name without its extension, that is without its last dot and what follows, as Tcl's
`file rootname`. -/
def withoutExtension (name : String) : String :=
  let reversed := name.toList.reverse
  if reversed.contains '.' then
    String.ofList ((reversed.dropWhile (· != '.')).drop 1).reverse
  else name

/-- The window's title without a game. -/
def noGameTitle : String := "LeanNES"

/-- The window's title with the game at `path`: "LeanNES – " and the file name without its
extension, cleaned; just "LeanNES" when nothing of the name is left. -/
def title (path : String) : String :=
  let name := clean nameLength (withoutExtension (fileName path))
  if name.isEmpty then noGameTitle else noGameTitle ++ " – " ++ name

/-! ## What the effect handler does -/

/-- Where the path of a file to read comes from. -/
inductive Source where
  /-- Chosen in the chooser, or in a native file panel that gives lean-gtk's grant. -/
  | chosen (grant : LeanGtk.Grant)
  /-- Dropped on the window. -/
  | dropped (grant : FileDrop.Grant)
  /-- Named on the command line or by the system: its file dialog, "Open With", a drop on the icon. -/
  | given (path : String)
  deriving DecidableEq, Repr

/-- The path to read. -/
def Source.path : Source → String
  | .chosen grant => grant.path
  | .dropped grant => grant.path
  | .given path => path

/-- Leave to read one file once. The number tells this request from every other. -/
structure Grant where
  /-- The number of the request. -/
  number : Nat
  /-- The file, and who named it. -/
  source : Source
  deriving DecidableEq, Repr

/-- What this part asks of the outside. The handler (`GUI.Main`) answers each with one `Reply`
that carries the same ticket or grant. -/
inductive Fx where
  /-- List the folder `ticket.directory`, a path with `/` between its parts. Answer
  `Reply.listed ticket (some entries)` with the names in it, without "." and "..": an entry is a
  `.directory` if it is a folder and a `.file` if it is a regular file, in both cases after
  following symbolic links. Leave out everything else (devices, pipes, sockets, broken links).
  Order, filtering and names that cannot be shown are dealt with here. Answer `none` if the
  folder cannot be listed. -/
  | list (ticket : FileChooser.Ticket)
  /-- Read the file `grant.source.path` and answer `Reply.read grant (.ok bytes)`.
  Open it without waiting (a pipe must not block the window), check on the open file that it is
  a regular file, and read nothing from anything else: a folder, device, pipe or socket is
  `.error` with a reason. Read at most `maxBytes + 1` bytes, whatever size the file claims: the
  one byte more is how `update` sees that a file is too long. A failure is `.error` with a short
  reason, without the path. Write nothing, and read no other file. -/
  | read (grant : Grant)
  /-- Open the system's file dialog in this folder, for the request with this number. There is nothing to
  answer. A dialog that is still open for an earlier request goes. -/
  | ask (number : Nat) (folder : String)
  /-- Answer `Reply.asked number` with what has become of that request, without waiting. -/
  | look (number : Nat)
  deriving DecidableEq, Repr

/-- What has become of the system's file dialog. -/
inductive Answer where
  /-- It is still open. -/
  | open
  /-- The user chose the file at this path. -/
  | chosen (path : String)
  /-- The user cancelled it, or it is gone. -/
  | cancelled
  /-- There is no such dialog here, or it failed. -/
  | unavailable
  deriving DecidableEq, Repr

/-- The answers of the effect handler. -/
inductive Reply where
  /-- The names in a folder, or `none` if it could not be listed. -/
  | listed (ticket : FileChooser.Ticket) (entries : Option (Array FileChooser.Entry))
  /-- The bytes of a file, or why it could not be read. -/
  | read (grant : Grant) (result : Except String ByteArray)
  /-- What has become of the system's file dialog. -/
  | asked (number : Nat) (answer : Answer)

/-! ## State and messages -/

/-- What this part shows over the game. -/
inductive Panel where
  /-- Nothing: the game or the start screen has the window. -/
  | closed
  /-- The file chooser. -/
  | choosing (chooser : FileChooser.State)
  /-- The box "This file cannot be played." with its explanation. -/
  | refused (explanation : String)

/-- The state of this part. It never holds a session or the bytes of a file. -/
structure State where
  /-- The folder in which the next chooser starts: at first the one the shell gives, later the
  one of the last file chosen. -/
  folder : String := "/"
  /-- The number of the next chooser or read. -/
  next : Nat := 0
  /-- What is shown. -/
  panel : Panel := .closed
  /-- The chooser shows every file, not only names ending in `.nes`. -/
  allFiles : Bool := false
  /-- The file being read, until its reply comes. -/
  reading : Option Grant := none
  /-- "Open Game" asks for the system's file dialog; the chooser is for when there is none. -/
  system : Bool := false
  /-- The number of the request for the system's dialog, while it is open. -/
  asking : Option Nat := none

/-- Whether the chooser or the box is open. The game gets no keys then. -/
def State.isOpen (s : State) : Bool :=
  match s.panel with
  | .closed => false
  | _ => true

/-- The messages of this part. -/
inductive Msg where
  /-- Open the system's file dialog or, without one, the file chooser. -/
  | open
  /-- Look whether the user has finished with the system's dialog. -/
  | look
  /-- Load this file: the way in for the command line and for the system's open-file event. -/
  | load (source : Source)
  /-- Files dropped on the window. The first is loaded, the others are ignored. -/
  | dropped (files : Array FileDrop.Grant)
  /-- A control of the chooser. -/
  | choose (input : FileChooser.Input)
  /-- Show every file, or only games again. -/
  | allFiles (on : Bool)
  /-- Close the chooser or the box. -/
  | close
  /-- An answer of the effect handler. -/
  | reply (answer : Reply)

/-- What the shell has to do about the game after an update. -/
inductive Outcome where
  /-- Nothing: the game, if there is one, goes on. -/
  | none
  /-- Replace the game by this session and the window's title by `title`. -/
  | loaded (session : Play.Session) (title : String)

/-- The result of `update`. -/
structure Step where
  /-- The new state. -/
  state : State
  /-- The effects to issue, in order. -/
  effects : List Fx := []
  /-- What happens to the game. -/
  outcome : Outcome := .none

/-! ## Update -/

/-- The most entries the chooser shows; it says so when a folder has as many. lean-gtk lays out
every row of a list, seen or not: with 500 rows one step of the chooser takes a second or two, and
with many more the window would seem to hang. -/
def maxEntries : Nat := 500

/-- Whether a name ends in `.nes`, in any letter case. -/
def isGame (name : String) : Bool := name.toLower.endsWith ".nes"

/-- The entries to show of a folder: the folders, then the files, each by name without regard to
case. Left out: files that are not games and names that begin with a dot, unless `all` is set;
names that lean-gtk's chooser refuses (it would refuse the whole folder for one of them); a name
that comes twice; and what is over `maxEntries`. -/
def visible (all : Bool) (entries : Array FileChooser.Entry) : Array FileChooser.Entry := Id.run do
  let wanted := entries.filter fun e =>
    FileChooser.basename e.name &&
      (all || (!e.name.startsWith "." && (e.kind == .directory || isGame e.name)))
  let keyed := wanted.map fun e => ((if e.kind == .directory then 0 else 1, e.name.toLower), e)
  let before := fun (a b : (Nat × String) × FileChooser.Entry) =>
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 &&
      (a.1.2 < b.1.2 || (a.1.2 == b.1.2 && a.2.name < b.2.name)))
  let mut seen : Std.HashSet String := ∅
  let mut out := #[]
  for (_, e) in keyed.qsort before do
    if out.size == maxEntries then break
    if !seen.contains e.name then
      seen := seen.insert e.name
      out := out.push e
  return out

/-- The lengths of the folders above `folder`, nearest first, as `FileChooser.State.parents`
wants them. With them the button "Up" works from the first folder on: lean-gtk itself takes
the folder a chooser starts in for the top. -/
def parents (folder : String) : List Nat := Id.run do
  let mut out := []
  let mut place := 0
  for c in folder.toList do
    if c == '/' then
      -- The first slash belongs to the root ("/", or "C:/"); a later one to no folder.
      let length := if out.isEmpty then place + 1 else place
      if length < folder.length then out := length :: out
    place := place + 1
  return out

/-- Go on with what the chooser's state machine answered. -/
private def follow (s : State) : FileChooser.Output → Step
  | .active chooser request =>
    { state := {s with panel := .choosing chooser}
      effects := request.toList.map fun (.list ticket) => .list ticket }
  | .finished none => {state := {s with panel := .closed}}
  | .finished (some choice) =>
    let grant : Grant := ⟨s.next, .chosen choice⟩
    -- The chooser is still in `s`, with the folder the file was chosen in.
    let folder := match s.panel with
      | .choosing chooser => chooser.ticket.directory
      | _ => s.folder
    { state := {s with folder, next := s.next + 1, panel := .closed, reading := some grant}
      effects := [.read grant] }

/-- Open a chooser in the folder of the state, or in "/" if lean-gtk refuses that name. -/
private def openChooser (s : State) : Step :=
  let start : String → Result FileChooser.Output := fun folder => do
    match ← FileChooser.start { id := s.next, mode := .openFile, title := "Open a NES Game" } folder with
    | .active chooser request =>
      return .active {chooser with parents := parents folder} request
    | other => return other
  match tryCatch (start s.folder) fun _ => start "/" with
  | .ok output => follow {s with next := s.next + 1, reading := none} output
  | .error _ => {state := s}

/-- Ask for the bytes of a file. The chooser and the box close; the game goes on. -/
private def read (s : State) (source : Source) : Step :=
  let grant : Grant := ⟨s.next, source⟩
  { state := {s with next := s.next + 1, panel := .closed, reading := some grant}
    effects := [.read grant] }

/-- The box's explanation: "<file name>: <reason>", both cleaned. -/
def explanation (path reason : String) : String :=
  clean nameLength (fileName path) ++ ": " ++ clean reasonLength reason

/-- Start the game in what the handler read. A file over the limit is refused here, before the
emulator sees it, whatever the handler does. -/
def loadBytes (result : Except String ByteArray) : Except String Play.Session := do
  let bytes ← result
  if bytes.size > maxBytes then throw tooLarge
  Play.load bytes

/-- One message. A reply to anything but the latest request changes nothing. -/
def update (msg : Msg) (s : State) : Step :=
  match msg with
  | .open =>
    if !s.system then openChooser s
    -- One dialog at a time.
    else if s.asking.isSome then {state := s}
    else {
      state := {s with next := s.next + 1, panel := .closed, reading := none, asking := some s.next}
      effects := [.ask s.next s.folder] }
  | .look => {state := s, effects := s.asking.toList.map .look}
  | .load source => read s source
  | .dropped files =>
    match files[0]? with
    | some first => read s (.dropped first)
    | none => {state := s}
  | .close => {state := {s with panel := .closed}}
  | .choose input =>
    match s.panel, input with
    -- Listings come through `Msg.reply` only, where they are filtered.
    | .choosing chooser, .user .. => follow s (FileChooser.step chooser input)
    | _, _ => {state := s}
  | .allFiles on =>
    match s.panel with
    | .choosing chooser =>
      -- The folder is listed again, now with the other filter.
      follow {s with allFiles := on} (FileChooser.step chooser (.user chooser.ticket .retry))
    | _ => {state := s}
  | .reply (.listed ticket entries) =>
    match s.panel with
    | .choosing chooser =>
      follow s (FileChooser.step chooser (.reply ticket (entries.map (visible s.allFiles))))
    | _ => {state := s}
  | .reply (.asked number answer) =>
    if s.asking != some number then {state := s} else
    let done := {s with asking := none}
    match answer with
    | .open => {state := s}
    | .cancelled => {state := done}
    | .unavailable => openChooser done
    | .chosen path => read {done with folder := folderOf path} (.given path)
  | .reply (.read grant result) =>
    if s.reading != some grant then {state := s} else
    let s := {s with reading := none}
    match loadBytes result with
    | .ok session => {state := s, outcome := .loaded session (title grant.source.path)}
    | .error reason =>
      {state := {s with panel := .refused (explanation grant.source.path reason)}}

/-- What a key does while the chooser or the box is open: Escape closes it. Tab, Enter, Space and
the arrow keys need nothing here: lean-gtk moves the focus, presses the focused button and
scrolls the list. The box's "OK" is lean-gtk's guarded default button: no key presses it, and a
click counts only after the pointer has rested on it for half a second. So Escape is the only
key that closes the box; Enter is left alone, because it is also the pad's Start. -/
def key (event : KeyEvent) (s : State) : Option Msg :=
  if s.isOpen && event.down && !event.repeat && event.logical == .escape then some .close else none

/-! ## View -/

/-- Accept dropped files at every node of a tree. lean-gtk gives a drop to the foremost node under
the pointer only, and that can be a text or a button of the start screen. -/
def acceptDrops {μ : Type} (receive : Array FileDrop.Grant → μ) (n : Node μ) : Node μ :=
  { n with
    handlers := {n.handlers with onFileDrop := some fun drop => receive drop.files}
    children := n.children.attach.map fun child => acceptDrops receive child.val }
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

/-- About how wide a character is in body text, in logical pixels, rather too much than too little:
the view does not know the fonts. -/
def charWidth (c : Char) : Nat :=
  if "ijltfrI.,:;'!|()[] ".contains c then 6
  else if "mwMW@%".contains c || c.toNat ≥ 0x1100 then 17
  else if c.isLower || c == '-' || c == '/' then 9
  else 11

/-- Break a text into lines of about `width` logical pixels at spaces, or inside a word that is
longer than a line. In a lean-gtk stack a text gets the height of its own line breaks only, so
one that is wrapped to the width loses every line after the first. -/
def breakLines (width : Nat) (text : String) : String := Id.run do
  -- Finished lines, the line being filled and its width.
  let mut out := ""
  let mut line := ""
  let mut used := 0
  for word in text.splitOn " " do
    let size := word.foldl (fun n c => n + charWidth c) 0
    if !line.isEmpty then
      if used + charWidth ' ' + size ≤ width then
        line := line.push ' '
        used := used + charWidth ' '
      else
        out := out ++ line ++ "\n"
        line := ""
        used := 0
    for c in word.toList do
      if !line.isEmpty && used + charWidth c > width then
        out := out ++ line ++ "\n"
        line := ""
        used := 0
      line := line.push c
      used := used + charWidth c
  return out ++ line

/-- The end of a folder's path that fits in about `width` logical pixels, with "…" for what is
left out, and without the characters that are not `printable`. -/
def shortFolder (width : Nat) (path : String) : String := Id.run do
  let shown := path.toList.filter printable
  let mut kept := []
  let mut used := charWidth '…'
  for c in shown.reverse do
    used := used + charWidth c
    if used > width then return String.ofList ('…' :: kept)
    kept := c :: kept
  return String.ofList kept

/-- The height the chooser needs besides its list: title, folder, buttons, the switch between games
and all files, and the space between them. -/
private def chooserRest : Len := 178

/-- The chooser as large as the window lets it be, up to 480 by 420. -/
private def chooserSize (window : Size) : Size := ⟨min 480 window.w, min 420 window.h⟩

/-- The chooser: lean-gtk's own, with a folder name that fits, and under it the switch between
games and all files, with a note when the list was cut. -/
private def chooserView {μ : Type} (size : Size) (all : Bool) (chooser : FileChooser.State)
    (send : Msg → μ) : View μ :=
  let model : FileChooser.Model := {
    title := chooser.ticket.dialog.title
    -- Beside the button "Up", inside the chooser's padding.
    directory := shortFolder (size.w.toRat.floor.toNat - 80) chooser.ticket.directory
    listing := chooser.listing
    name := chooser.name
    accept := "Open"
    canConfirm := chooser.candidate.isSome
    canGoUp := !chooser.parents.isEmpty
    save := false
    directoriesOnly := false }
  let full : Bool := match chooser.listing with
    | .ready entries => entries.size ≥ maxEntries
    | _ => false
  VStack (alignment := .leading) (spacing := 0) do
    FileChooser.view model (fun action => send (.choose (.user chooser.ticket action)))
      (max 40 (size.h - chooserRest))
    (HStack do
      Button (if all then "Show only .nes files" else "Show all files") (send (.allFiles !all))
      if full then (Text s!"First {maxEntries} only").font .caption).insets ⟨0, 12, 12, 12⟩

/-- `base` (the game or the start screen) in a window of size `window`, with the chooser or the
box over it if one is open. A file can be dropped anywhere on it.

The chooser fits the smallest window, 256 by 240, but its list then shows less than two rows; from
512 by 480 on it shows six. -/
def view {μ : Type} (window : Size) (base : View μ) (s : State) (send : Msg → μ) : View μ :=
  let whole : View μ := match s.panel with
    | .closed => base
    | .choosing chooser =>
      let size := chooserSize window
      Sheet window base "files.choose" size (chooserView size s.allFiles chooser send)
    | .refused text =>
      -- 264 is the height of the smallest window with its menu bar: all of that one is covered.
      let size : Size := ⟨min 400 window.w, min 264 window.h⟩
      -- Inside the padding of the box, and beside a scroll bar if the text is long.
      let width := size.w.toRat.floor.toNat - 56
      -- The heading's letters are larger than the body's.
      Sheet window base "files.refused" size
        (Alert (breakLines (width * 4 / 5) "This file cannot be played.") (breakLines width text)
          ⟨"OK", send .close, true, false⟩)
  whole.mapNodes (acceptDrops (send ∘ .dropped))

end GUI.Files
