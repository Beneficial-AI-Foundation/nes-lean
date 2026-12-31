import CODE.Nes.Frontend.Image
import GUI.App
import GUI.Dialog
import GUI.Sound
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Driver.Run
import LeanGtk.Graphics.Png.Decode

/-!
# `leannes`: the program (GUI_PLAN.md section 4, rows 12 and 13)

The only module of the app with `IO`. It reads the command line, carries out the effects of
`GUI.App` (sound, one folder's names, one file's bytes), hands a link to the desktop, and runs the window on lean-gtk's X11
client. `GUI.MacRun` runs it on lean-gtk's AppKit loop and `GUI.Win` on its Win32 loop.

It opens the files it is asked for, local connections to the X server, and one to the sound server, whose
cookie file lean-gtk reads (on macOS and Windows the sound device instead). It
opens no other connection, so not the desktop's message bus either. It starts other programs in two cases:
the desktop's own for opening an address, `xdg-open` (`open` on macOS, `rundll32` on Windows), for a link that the user pressed,
and on X11 the desktop's file dialog (`GUI.Dialog`) for Open Game; what those and the browser then do is theirs.

## Links

lean-gtk's client without the message bus ignores `Cmd.openURI`. So `program` turns that command into
an effect of its own, `Fx.openLink`. lean-gtk checks the user's
gesture only for its own command, not for an effect, so `translate` keeps the rule itself: the command
must come from a message `.gesture` whose event can press a control, and carry that message's token.
lean-gtk alone sends that message, once for each real event, and `Start.update` answers it with at
most one address. The effect goes out in the same step, so no old gesture is used. And the address
must be one of `links`.

## A window for each size

On X11 lean-gtk does not resize an open window (Q20 in the ledger). So `program` gives the window
another key for each size: lean-gtk then closes the old window and opens a new one. An answer to an
effect goes to the window that asked, and is thrown away when that window is gone. The file chooser
needs this care: at size 1 it opens a window of size 2 and at once asks for a folder's names. So
`program` keeps such an effect back until the new window says that it is on the screen.

## The window on the Mac

lean-gtk's AppKit loop has one window, which it can neither resize nor give another title. So there the
window's key names the size and the title, and `runMac` does what the X11 client does for a new key:
it ends the loop, which closes the window, and starts another one with the same model
(`inOneWindow`). The new window is in the middle of the screen, wherever the old one was.

lean-gtk draws a window with as many pixels as the screen has. On a Retina screen, where a point is two
pixels wide, that is too slow for a running game: drawing a picture and handing it to macOS then takes 4 to
5 ms at size 3 and 5 to 6 ms at size 4, against 1 ms at size 3 with one pixel a point, and the emulator alone needs 12 of the 16.6 ms of
a frame. So while a game runs `runMac` tells
lean-gtk that a point is one pixel (`onePixelAPoint`), as `runX11` does, and macOS enlarges the picture;
`GUI.MacRun` has it make each pixel a square of screen pixels. While nothing moves (`still`: the start
screen, a paused game) the window is drawn once with the screen's own pixels, so that the text is sharp.

lean-gtk puts the frame messages on multiples of `Host.Config.interval`, here `Pace.period`, however late a
wait ends: 60.0988 in a second. Its pictures go to the window through surfaces shared with macOS
(`AppKit.surfaces`), of which it writes only the rows that changed.

This module declares none of the native functions, which only the Mac program is linked with: they
come in as an `AppKit`. So the tests can run `runMac` with a made-up one. The native menu bar and the
open panel are in `GUI.Mac`.

## Why not `Driver.run`

`LeanGtk.Driver.Config` has no field for the window's icon, nor for the rule which controls take the
keyboard (`Menus.focusable`), without which Tab and Enter open a menu in the middle of a game.
`runX11` therefore puts the same public parts together as `LeanGtk.Driver.run` and passes both on.
-/

namespace GUI.Main

open LeanGtk

/-- The app's version. `SRC/packaging/package.py` checks that it is the same everywhere. -/
def version : String := "1.0.0"

/-! ## The command line -/

/-- What `--help` prints. -/
def usage : String :=
  "LeanNES " ++ version ++ ": a NES emulator written in Lean 4, with proofs about the console it emulates.\n\
   \n\
   Usage: leannes [<game.nes>]          (LeanNES in the Mac app, LeanNES.exe on Windows)\n" ++
  "       leannes --help | --version\n\
   \n\
   Without a game file the window opens on its start screen: open a game file there or with\n\
   File > Open Game. No game is included. Keys: arrow keys = control pad, X = A, Z = B,\n\
   Enter = Start, Tab or right Shift = Select, P = pause, R = reset.\n\
   \n" ++
  "  --help      show this text\n" ++
  "  --version   show the version\n" ++
  "  --selftest <game.nes> <frames> <out.ppm>\n" ++
  "              run the game without a window and write the last picture (for the release build)\n"

/-- What the command line asks for. -/
inductive Command where
  | help
  | version
  /-- Run a game without a window and write its last picture. -/
  | selftest (game frames out : String)
  /-- Open the window, with a game if one is named. -/
  | window (game : Option String)
  /-- The arguments are not understood, and why. -/
  | wrong (reason : String)
  deriving DecidableEq, Repr

/-- Read the arguments. The Finder of an older macOS adds one that begins with `-psn_`. -/
def parse (args : List String) : Command :=
  let args := if System.Platform.isOSX then args.filter (!·.startsWith "-psn_") else args
  match args with
  | [] | [""] => .window none
  | ["--help"] | ["-h"] => .help
  | ["--version"] => .version
  | ["--selftest", game, frames, out] => .selftest game frames out
  | [word] => if word.startsWith "-" then .wrong "unknown option" else .window (some word)
  | _ => .wrong "give at most one game file"

/-! ## Files -/

/-- A short reason for a failure, without the path. -/
def reasonOf : IO.Error → String
  | .noFileOrDirectory .. | .noSuchThing .. => "the file does not exist"
  | .permissionDenied .. => "you do not have permission to read the file"
  | _ => "the file cannot be read"

/-- Up to `limit` bytes from the start of an open file. -/
partial def readUpTo (limit : Nat) (file : IO.FS.Handle) (bytes : ByteArray := .empty) :
    IO ByteArray := do
  if bytes.size ≥ limit then return bytes
  let more ← file.read (min 1048576 (limit - bytes.size)).toUSize
  if more.isEmpty then return bytes
  readUpTo limit file (bytes ++ more)

/-- Read a game file, as `Files.Fx.read` says: only a regular file, and at most
`Files.maxBytes + 1` bytes.

Lean's library can neither open a file without waiting nor ask an open file what it is. So the kind
is asked by the path just before it is opened: a pipe put in the file's place in between would
make the window wait. -/
def readGame (path : String) : IO (Except String ByteArray) := do
  try
    match (← System.FilePath.metadata path).type with
    | .file => return .ok (← IO.FS.withFile path .read (readUpTo (Files.maxBytes + 1)))
    | .dir => return .error "this is a folder"
    | _ => return .error "this is not an ordinary file"
  catch e => return .error (reasonOf e)

/-- The names in a folder, as `Files.Fx.list` says. A name that is not UTF-8 has no exact form as a
`String`; its file is then not found and left out, as a broken link is. -/
def listFolder (path : String) : IO (Option (Array FileChooser.Entry)) := do
  try
    let mut entries := #[]
    for entry in ← System.FilePath.readDir path do
      let kind : Option FileChooser.Kind ← try
          match (← entry.path.metadata).type with
          | .dir => pure (some .directory)
          | .file => pure (some .file)
          | _ => pure none
        catch _ => pure none
      if let some kind := kind then entries := entries.push ⟨entry.fileName, kind⟩
    return some entries
  catch _ => return none

/-- Carry out one effect; the table in `GUI.App` says how. The answer `none` acknowledges it.
The two effects for sound go to `output`, the two for the system's file dialog to `dialog`. -/
def perform (output : Sound.Output) (dialog : Dialog) : App.Fx → IO (Option Files.Reply)
  | .shell fx => do output.play fx; return none
  | .files (.list ticket) => return some (.listed ticket (← listFolder ticket.directory))
  | .files (.read grant) => return some (.read grant (← readGame grant.source.path))
  | .files (.ask number folder) => do dialog.ask number folder; return none
  | .files (.look number) => return some (.asked number (← dialog.look number))

/-! ## Links -/

/-- Every address that the window can open: the links of the start screen and the one in About. -/
def links : List String := Start.freeGames.map (·.2) ++ [Start.projectAddress]

/-- Whether an address may be opened: one of `links`, and https. -/
def mayOpen (address : String) : Bool := links.contains address && address.startsWith "https://"

/-- The system's program that opens an address, and what comes before the address in its arguments. On
Windows it is named by its whole path, as Windows looks in the program's own folder first. -/
def opener : IO (String × Array String) := do
  if System.Platform.isWindows then
    let root := (← IO.getEnv "SystemRoot").getD "C:\\Windows"
    return (root ++ "\\System32\\rundll32.exe", #["url.dll,FileProtocolHandler"])
  return (if System.Platform.isOSX then "/usr/bin/open" else "xdg-open", #[])

/-- A started opener: nothing is written to it or read from it. -/
abbrev Opener := IO.Process.Child { stdin := .null, stdout := .null, stderr := .null }

/-- Start `command` with the address as its last argument, after `before`, without a shell, in a session of its own,
and do not wait for it: it may be the browser itself, and goes on when the window is closed. If it
cannot be started nothing happens.

`started` holds the openers not yet known to have ended. Each call first asks which have, without
waiting, so that ended ones do not pile up as zombies. A task that waits for each would be simpler,
but Lean may wait for such a task when the program ends. -/
def openAddress (started : IO.Ref (List Opener)) (address command : String)
    (before : Array String := #[]) : IO Unit := do
  let running ← (← started.swap []).filterM fun child => do
    try return (← child.tryWait).isNone catch _ => return false
  let new ← try
      let child ← IO.Process.spawn {
        cmd := command, args := before.push address, setsid := true
        stdin := .null, stdout := .null, stderr := .null }
      pure [child]
    catch _ => pure []
  started.modify (new ++ running ++ ·)

/-- What the program on a display asks of its effect handler. -/
inductive Fx where
  /-- An effect of the app. -/
  | app (fx : App.Fx)
  /-- Hand an address to the desktop. Only `translate` makes it, for an address that `mayOpen`. -/
  | openLink (address : String)
  deriving DecidableEq

/-- Carry out one effect of `program`, like `perform`. -/
def carryOut (output : Sound.Output) (started : IO.Ref (List Opener)) (dialog : Dialog) :
    Fx → IO (Option Files.Reply)
  | .app fx => perform output dialog fx
  | .openLink address => do
    let (command, before) ← opener
    openAddress started address command before
    return none

/-- The command with another type of effects. -/
def mapEffect {μ ε φ : Type} (f : ε → φ) : Cmd μ ε → Cmd μ φ
  | .app fx => .app (f fx)
  | .task job => .task job
  | .after delay message => .after delay message
  | .clipboardWrite act text => .clipboardWrite act text
  | .clipboardRead reply => .clipboardRead reply
  | .openURI act address => .openURI act address
  | .notify act request => .notify act request
  | .removeNotification act id => .removeNotification act id
  | .openDialog act request => .openDialog act request
  | .startDrag act text => .startDrag act text
  | .focus id => .focus id
  | .scrollTo id offset animation => .scrollTo id offset animation
  | .announce text => .announce text
  | .closeWindow => .closeWindow
  | .quit => .quit

/-- The token of a message that is a gesture of the user which can press a control. -/
def gesture : App.Msg → Option UserActivation
  | .start (.gesture event token) => if Start.canPress event then some token else none
  | _ => none

/-- A command of the app as one of `program`. `token` is the gesture of the message that led to it.
A link becomes an effect if it has that token and `mayOpen` its address, and is dropped otherwise.
No other command changes. -/
def translate (token : Option UserActivation) : Cmd App.Msg App.Fx → Option (Cmd App.Msg Fx)
  | .openURI act address =>
    if token == some act && mayOpen address then some (.app (.openLink address)) else none
  | cmd => some (mapEffect .app cmd)

/-! ## The icon -/

/-- `assets/icon/leannes.ico`, the app's icon in several sizes, in hexadecimal: built into the
program, so that it runs from anywhere. `include_str` reads only text, and an elaborator of our own
would link Lean's compiler into the program, so the digits are a file beside this one. The test
`main.icon` compares them with the icon. To write them again, in `SRC/GUI`:
`python3 -c "print(open('../../assets/icon/leannes.ico','rb').read().hex())" > GUI/leannes.ico.hex` -/
private def iconDigits : String := include_str "leannes.ico.hex"

/-- The bytes that pairs of lower-case hexadecimal digits stand for; everything else is skipped. -/
private def ofHex (digits : String) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (digits.utf8ByteSize / 2)
  let mut high : Option UInt8 := none
  for c in digits.toUTF8 do
    let some value := if 48 ≤ c && c ≤ 57 then some (c - 48)
      else if 97 ≤ c && c ≤ 102 then some (c - 87) else none
      | continue
    match high with
    | none => high := some value
    | some h =>
      bytes := bytes.push (h * 16 + value)
      high := none
  return bytes

/-- The app's icon file. -/
def iconFile (_ : Unit) : ByteArray := ofHex iconDigits

/-- The pictures in an icon file of PNG pictures, those up to 128 pixels wide. The file is a header
of 6 bytes with the number of pictures at place 4, 16 bytes about each picture, with its length at
place 8 and its start at place 12, and the pictures. -/
def iconImages (file : ByteArray) : Result (Array Image) := do
  let number := fun (place size : Nat) =>
    (List.range size).foldr (init := 0) fun i n => n * 256 + (file[place + i]?.getD 0).toNat
  let mut images := #[]
  for i in [:number 4 2] do
    let place := 6 + 16 * i
    -- A width of 0 stands for 256.
    if number place 1 != 0 then
      let start := number (place + 12) 4
      images := images.push (← Png.decode .default (file.extract start (start + number (place + 8) 4)))
  return images

/-! ## The program: `GUI.App` with a window for each size -/

/-- The app's model, and what waits for a new window. -/
structure Model where
  /-- The window's state. It holds the only reference to the session. -/
  app : App.Model
  /-- The window's key has changed, and the window for it is not yet on the screen. -/
  waiting : Bool := false
  /-- Effects with an answer, kept back until then, in order. -/
  held : List (Cmd App.Msg Fx) := []

/-- The key of the window: one for each size that is shown, and on the Mac for each title too. -/
def windowKey (m : App.Model) : WindowKey :=
  let size := s!"size {Shell.shownSize m.shell.size m.choosing}"
  .named (if m.shell.backend == .mac then s!"{size} {m.shell.title}" else size)

/-- Whether a command is an effect whose answer matters. -/
def answered : Cmd App.Msg Fx → Bool
  | .app (.app (.files _)) => true
  | _ => false

/-- One message: `App.update`, with its links as effects. When the window's key changes, the keys are released, as their release goes
to a window that is no more, and effects with an answer wait for the new window. The model is taken
apart so that the session keeps its one owner. -/
def update (msg : App.Msg) (m : Model) : Model × List (Cmd App.Msg Fx) :=
  let token := gesture msg
  let ⟨app, waiting, held⟩ := m
  let waiting := waiting && !(msg matches .shell (.window .mapped))
  let before := windowKey app
  let (app, cmds) := App.update msg app
  let cmds := cmds.filterMap (translate token)
  if windowKey app != before then
    let app := { app with shell := { app.shell with pad := app.shell.pad.releaseAll } }
    (⟨app, true, held ++ cmds.filter answered⟩, cmds.filter (!answered ·))
  else if waiting then
    (⟨app, true, held ++ cmds.filter answered⟩, cmds.filter (!answered ·))
  else (⟨app, false, []⟩, held ++ cmds)

/-- LeanNES as it runs on a display. Run it with `App.host`. -/
def program (s : App.Settings) : Program Model App.Msg Fx Files.Reply where
  init := let (app, cmds) := App.init s; ({ app }, cmds.filterMap (translate none))
  update := update
  scene m := { App.scene m.app with key := windowKey m.app }
  subscriptions m := App.subscriptions m.app
  onEffect := (App.program s).onEffect

/-! ## The display -/

/-- The X server and screen that `DISPLAY` names, and the leave to use it: from the authority file,
or none if there is no entry, as other X11 programs do it. -/
def display : IO (Nat × Nat × ByteArray × ByteArray) := do
  let (number, screen) ← Driver.checked (X11.Startup.display ((← IO.getEnv "DISPLAY").getD ""))
  let (name, token) ← try Driver.credentials number none catch _ => pure (.empty, .empty)
  return (number, screen, name, token)

/-- The height of the screen in pixels. lean-gtk does not tell it to a program, so this asks on a
short connection of its own: the X server's first answer has it. `none` if there is no good answer
within two seconds. -/
def screenHeight : IO (Option Nat) := do
  try
    let (number, screen, name, token) ← display
    Driver.Posix.withSocket number fun socket => do
      let hello ← Driver.checked (X11.Wire.Setup.request .default name token)
      if (← socket.write hello) != hello.size then return none
      let mut reader := Bytes.Reader.ofBytes .empty "X11"
      let stop := (← IO.monoMsNow) + 2000
      repeat
        let need ← Driver.checked (X11.Client.setupNeed .default reader)
        if need == 0 then break
        let now ← IO.monoMsNow
        if now ≥ stop then return none
        discard <| socket.poll false (some (stop - now))
        if let some bytes ← socket.read need then
          if bytes.isEmpty then return none
          reader ← Driver.checked (X11.Client.append .default reader bytes)
      let (client, _) ← Driver.checked (X11.Client.connect .default reader screen)
      return some client.choice.screen.height.toNat
  catch _ => return none

/-- A height with which the window starts at size 2, for a screen whose height is not known. -/
def unknownHeight : Nat := 620

/-- Run a program on the X server until its window is closed, with this icon and host
configuration. This is `LeanGtk.Driver.run` with two settings more; see the module's text. It has no
way to open a second connection. A pixel of the window is a pixel of the screen, whatever scale the
desktop asks for: that is what the sizes 1 to 4 mean. -/
def runX11 {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (icons : Array Image)
    (host : Host.Config μ .default) (effect : ε → IO (Option ρ)) : IO Driver.Stats := do
  let (number, screen, name, token) ← display
  let jobs ← IO.mkRef ({} : Driver.XHost.Registry μ ρ (_root_.Task μ))
  let ops : Driver.XHost.Ops IO Driver.Posix.Socket μ ε ρ (_root_.Task μ) := {
    checked := Driver.checked
    attempt := fun action => do
      try return .ok (← action) catch e => return .error (.protocol "X11" e.toString)
    defaultDisplay := return (← IO.getEnv "DISPLAY").getD ""
    credentials := fun _ => return (name, token)
    startupFonts := Driver.startupFonts
    display := Driver.Posix.withDisplay
    clock := Driver.Posix.now
    entropy := IO.getRandomBytes 16
    read := Driver.Posix.Socket.read
    write := fun socket bytes offset => socket.write bytes offset
    checkedWrite := Driver.Posix.Socket.writeChecked
    checkedReport := Driver.Posix.Socket.writeReported
    claimReport := Driver.Posix.Socket.writeGuarded
    poll := Driver.Posix.Socket.poll
    pair := Driver.Posix.Socket.pollPair
    wait := Driver.Posix.Socket.wait
    waitPair := Driver.Posix.Socket.waitPair
    close := Driver.Posix.Socket.close
    peer := fun _ _ => throw (.userError "no second connection")
    jobs := Driver.jobOps effect
    get := jobs.get
    save := jobs.set
    drive := fun initial step => Driver.drive initial step
    -- As lean-gtk's own driver: pictures go through memory shared with a local X server.
    reserve := if System.Platform.isOSX then none else some fun size => do
      let segment ← Driver.Shm.Segment.create size
      return { fill := segment.write, attach := fun socket packet => socket.attach segment packet } }
  let cfg : X11.Backend.Config μ .default := {
    -- The size is only for a window that does not say its own.
    startup := { title := "", size := ⟨256, 264⟩, screen, icons, scale := some .one, xsettings := true }
    fonts := ← Driver.startupFonts none
    background := .ofRgb 0 0 0
    host, applicationName := "LeanNES" }
  try
    Driver.Posix.withSocket number fun socket =>
      Driver.XHost.run ops socket p cfg name token .ordinary none .display (sharedMemory := true)
  finally (← jobs.get).cleanup ops.jobs

/-! ## The Mac -/

/-- lean-gtk's native side on the Mac, as `LeanGtk.Driver.Mac` declares it: a clock in nanoseconds, one
window, its input records, its picture, and the services. `GUI.MacRun` has the real one. -/
structure AppKit where
  now : IO Nat
  openWindow : UInt32 → UInt32 → String → IO Unit
  closeWindow : IO Unit
  /-- Give the open window its title and the bounds of its size. -/
  configure : Mac.Loop.Settings → IO Unit
  /-- Wait at most so many milliseconds for an input record. -/
  next : UInt32 → IO (Option ByteArray)
  /-- Show a picture of this width and height, in RGBA. With `surfaces` only when those fail. -/
  present : UInt32 → UInt32 → ByteArray → IO Unit
  /-- The picture that the window holds, of this width and height, at most so many bytes: RGBA from
  `present`, BGRA from a surface. -/
  readback : UInt32 → UInt32 → UInt32 → IO ByteArray
  service : UInt64 → Mac.Service.Rows → IO Unit
  transfer : UInt32 → UInt64 → UInt64 → ByteArray → UInt32 → IO ByteArray
  publish : UInt64 → Mac.Ax.Rows → IO Unit
  /-- Memory shared with the window server, in which pictures are shown without a copy of the whole. -/
  surfaces : Option (Mac.Surfaces.Ops IO) := none
  /-- Say whether the place under a file that is dragged over the window takes it. -/
  dragAnswer : Option (Bool → IO Unit) := none

/-- `kit`, with `seen` called after each picture that was shown; it is told whether that was a surface. -/
def AppKit.watched (kit : AppKit) (seen : Bool → IO Unit) : AppKit :=
  { kit with
    present := fun w h pixels => do kit.present w h pixels; seen false
    surfaces := kit.surfaces.map fun ops => { ops with
      assign := fun slot => do
        let code ← ops.assign slot
        if code == 0 then seen true
        return code } }

/-- Whether an input record of lean-gtk's `c/macos/lgtk_appkit.h` tells the window's size: tag 1. -/
def isSize (record : ByteArray) : Bool :=
  record.size == 128 && record.extract 0 4 == ⟨#[1, 0, 0, 0]⟩

/-- A record of the window's size then says that a point is one pixel: its field `scale64`, the four bytes
from 32 on, becomes 64. Any other record stays as it is. -/
def onePixelAPoint (record : ByteArray) : ByteArray :=
  if isSize record then
    record.extract 0 32 ++ ⟨#[64, 0, 0, 0]⟩ ++ record.extract 36 128
  else record

/-- Whether the picture stands still, so that there is time to draw it with the screen's own pixels: no game
is loaded, or it is paused. -/
def still (m : App.Model) : Bool := !m.shell.loaded || m.shell.paused

/-- An effect of a program that runs in one window after another. -/
inductive Step (σ ε : Type) where
  /-- An effect of the program itself. -/
  | inner (fx : ε)
  /-- From now on the window is drawn with the screen's own pixels, or with one pixel a point. -/
  | sharp (on : Bool)
  /-- The window is to be closed, and the program goes on from this model in another one. -/
  | leave (model : σ)

/-- The program `p` from this start until `key` of its model changes. Then it hands its model over and
quits. Until then it says when `still` of its model changes. The model is `none` after that: it has moved into the effect, so that the session keeps its
one owner. Messages that still come are dropped. -/
def inOneWindow {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (key : σ → WindowKey) (still : σ → Bool)
    (start : σ × List (Cmd μ ε)) :
    Program (Option σ) μ (Step σ ε) ρ where
  init := (some start.1, start.2.map (mapEffect .inner))
  update msg
    | none => (none, [])
    | some m =>
      let before := key m
      let stood := still m
      let (m, cmds) := p.update msg m
      let cmds := cmds.map (mapEffect .inner)
      if key m != before then (none, cmds ++ [.app (.leave m), .quit])
      else if still m != stood then
        let on := still m
        (some m, cmds ++ [.app (.sharp on)])
      else (some m, cmds)
  scene
    | none => Window "" Spacer
    | some m => p.scene m
  subscriptions
    | none => []
    | some m => p.subscriptions m
  onEffect := p.onEffect

/-- Run a program on the Mac until it quits, in a new window whenever `key` of its model, the key of its
window, changes. `moved` is applied to the model for each new window: there lean-gtk's clock begins at 0 again.
While `still` holds, the window is drawn with the screen's own pixels, otherwise with one pixel a point. When that
changes, lean-gtk is given the window's last size record once more, as if the window had moved to a screen
of the other kind. The first picture after the change is still drawn in the old way.
`services` are lean-gtk's, for a native menu bar and panels. With `readBack` every picture is read back
from the window and compared; a difference is an error. The result adds up all windows.

lean-gtk's loop keeps the program it was started with, and so the model with which the window was opened.
The first frame in a new window therefore copies the console, once, and the old copy stays in memory
until the window is closed. -/
def runMac {σ μ ε ρ : Type} (kit : AppKit) (p : Program σ μ ε ρ)
    (key : σ → WindowKey) (moved : σ → σ) (still : σ → Bool) (host : Host.Config μ .default) (effect : ε → IO (Option ρ))
    (services : Mac.Service.Config (Option σ) μ := {}) (readBack : Bool := false) :
    IO Mac.Loop.Stats := do
  let left : IO.Ref (Option σ) ← IO.mkRef none
  let sharp ← IO.mkRef true
  -- The window's last size record as it came from AppKit, and whether lean-gtk needs it again.
  let size ← IO.mkRef ByteArray.empty
  let again ← IO.mkRef false
  let adapt := fun (record : ByteArray) => return if ← sharp.get then record else onePixelAPoint record
  let ops : Mac.Loop.Ops IO μ (Step σ ε) ρ (_root_.Task μ) := {
    now := kit.now, openWindow := kit.openWindow, closeWindow := kit.closeWindow
    configure := kit.configure, dragAnswer := kit.dragAnswer
    next := fun ms => do
      if ← again.swap false then return some (← adapt (← size.get))
      let some record ← kit.next ms | return none
      if isSize record then size.set record
      return some (← adapt record)
    present := kit.present, readback := kit.readback
    jobs := Driver.jobOps fun
      | .inner fx => effect fx
      | .sharp on => do
        sharp.set on
        let record ← size.get
        -- On a screen with one pixel a point both ways are the same.
        again.set (onePixelAPoint record != record)
        return none
      | .leave model => do left.set (some model); return none }
  let cfg : Mac.Loop.Config μ .default := {
    backend := {
      fonts := ← Driver.startupFonts none, background := .ofRgb 0 0 0, host
      applicationName := "LeanNES" }
    checkFrames := readBack }
  let mut start := p.init
  let mut total : Mac.Loop.Stats := {}
  repeat
    sharp.set (still start.1)
    again.set false
    let first ← Driver.checked (Mac.Loop.start (inOneWindow p key still start) cfg .ordinary services)
    let stats ← Driver.drive first
      (fun s => do Driver.checked (← Mac.Loop.perform ops s (some (Mac.Service.send kit.service))
        (some (Mac.Service.transfer kit.transfer)) (some kit.publish) kit.surfaces))
      (Mac.Loop.cleanup ops)
    total := { frames := total.frames + stats.frames, checked := total.checked + stats.checked
               code := stats.code
               surfaces := total.surfaces + stats.surfaces, reused := total.reused + stats.reused
               refused := total.refused + stats.refused, refusal := total.refusal <|> stats.refusal
               unchanged := total.unchanged + stats.unchanged, merged := total.merged + stats.merged }
    match ← left.swap none with
    | none => break
    | some model => start := (moved model, [])
  return total

/-- `moved` for `program`: the game's clock takes a new starting point. The pad needs nothing, as
`update` has released its keys. -/
def restartClock (m : Model) : Model :=
  let ⟨app, waiting, held⟩ := m
  let ⟨shell, start, files, menus, soundDevice, version⟩ := app
  let shell := { shell with game := shell.game.map fun game => { game with clock := game.clock.restart } }
  ⟨⟨shell, start, files, menus, soundDevice, version⟩, waiting, held⟩

/-- Say what went wrong. The exit code is 1. -/
def fail (what : String) : IO UInt32 := do
  IO.eprintln s!"LeanNES: {what}"
  return 1

/-- Open the window and run it until it is closed. The file dialog starts in the folder the
program was started in. -/
def runWindow (game : Option String) : IO UInt32 := do
  try
    Sound.withOutput Driver.Audio.withSession fun output => do
      let settings : App.Settings := {
        backend := .x11, version, game
        screenHeight := (← screenHeight).getD unknownHeight
        folder := (← IO.currentDir).toString
        soundDevice := output.ready, systemDialog := true }
      -- An icon that cannot be read is no reason not to start.
      let icons := (iconImages (iconFile ())).toOption.getD #[]
      let started ← IO.mkRef []
      let kde := Dialog.isKde ((← IO.getEnv "XDG_CURRENT_DESKTOP").getD "")
      let dialog ← Dialog.desktop (Dialog.commands kde)
      try return (← runX11 (program settings) icons App.host (carryOut output started dialog)).code
      finally dialog.close
  catch e => fail (toString e)

/-! ## `--selftest` -/

/-- The app on lean-gtk's runtime without a display. -/
private abbrev State := Runtime.State App.Model App.Msg .default

/-- What a selftest counts: messages with sound (one for each frame), samples, and those that are
not silent. -/
structure Heard where
  frames : Nat := 0
  samples : Nat := 0
  sounding : Nat := 0

/-- Count the samples of one frame, two bytes each. -/
def Heard.add (h : Heard) (sound : ByteArray) : Heard :=
  let n := sound.size / 2
  { frames := h.frames + 1, samples := h.samples + n
    sounding := n.fold (init := h.sounding) fun k _ count =>
      if sound[2 * k]! == 0 && sound[2 * k + 1]! == 0 then count else count + 1 }

/-- Go on after a step of the runtime: carry out the effects with `perform`, count the sound, and give
the runtime everything that follows. -/
private partial def follow (p : Program App.Model App.Msg App.Fx Files.Reply) (state : State)
    (out : HostOutput App.Msg App.Fx) (heard : Heard) : IO (State × Heard) := do
  if let some e := out.errors.head? then throw (.userError (toString e))
  let mut state := state
  let mut heard := heard
  for (id, fx) in out.effects do
    if let .shell (.pcm sound) := fx then heard := heard.add sound
    let answer := match ← perform Sound.silent .none fx with
      | some reply => HostInput.effectDone id reply
      | none => .acknowledge id
    let (next, out) := Runtime.step p state answer
    (state, heard) ← follow p next out heard
  match Runtime.continuation (ρ := Files.Reply) state out with
  | none => return (state, heard)
  | some event =>
    let (next, out) := Runtime.step p state event
    follow p next out heard

/-- Run the game at `path` for `frames` frames through the whole app, `App.program` on lean-gtk's
runtime, without a display and without a sound device. Returns the picture that the window shows at
the end, as packed RGB, and what was heard.

The window is the one of macOS at size 1, which has no menu bar in it: then the picture is the whole
window, and lean-gtk draws it by copying. With the menu bar every pixel is computed. -/
def selftest (path : String) (frames : Nat) : IO (ByteArray × Heard) := do
  let p := App.program { backend := .mac, version, game := some path }
  let config : Runtime.Config App.Msg .default := {
    context := { fonts := ← Driver.startupFonts none, constraints := .tight (Shell.windowSize 1) }
    target := { w := Shell.width, h := Shell.height }
    host := App.host }
  let (state, out) := Runtime.start p config
  let (state, heard) ← follow p state out {}
  if let .refused why := state.model.files.panel then throw (.userError why)
  unless state.model.shell.loaded do throw (.userError "the game did not start")
  let mut state := state
  let mut heard := heard
  -- The first reading of the clock only sets the starting point.
  for k in [0:frames + 1] do
    let (next, out) := Runtime.step p state (.clock ((k + 1) * Pace.period))
    (state, heard) ← follow p next out heard
  if heard.frames != frames then
    throw (.userError s!"{heard.frames} frames were run instead of {frames}")
  let some front := state.front | throw (.userError "nothing is shown")
  let rgba := front.surface.bytes
  let pixels := Shell.width * Shell.height
  let rgb := pixels.fold (init := ByteArray.emptyWithCapacity (3 * pixels)) fun i _ rgb =>
    ((rgb.push rgba[4 * i]!).push rgba[4 * i + 1]!).push rgba[4 * i + 2]!
  return (rgb, heard)

/-- `--selftest`: run the game, write the last picture as a PPM file, and print how much sound there
was, in the words that `package.py` looks for. -/
def runSelftest (game frames out : String) : IO UInt32 := do
  let some count := frames.toNat? | fail "selftest: the number of frames is not a whole number"
  try
    let (rgb, heard) ← selftest game count
    try IO.FS.writeBinFile out (Nes.Frontend.ppm rgb Shell.width Shell.height)
    catch _ => return ← fail "selftest: cannot write the picture"
    IO.println s!"selftest: {count} frames, {heard.samples} sound samples, \
      {heard.sounding} of them not silent"
    return 0
  catch e => fail s!"selftest: {e}"

/-! ## The program -/

/-- LeanNES. Returns the exit code: 0 when all went well, 1 when something failed, 2 for arguments
that are not understood. -/
def main (args : List String) : IO UInt32 := do
  match parse args with
  | .help => IO.print usage; return 0
  | .version => IO.println s!"LeanNES {version}"; return 0
  | .wrong reason => IO.eprint s!"LeanNES: {reason}\n\n{usage}"; return 2
  | .selftest game frames out => runSelftest game frames out
  | .window game => runWindow game

end GUI.Main
