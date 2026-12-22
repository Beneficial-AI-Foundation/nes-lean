import CODE.Nes.Frontend.Image
import GUI.App
import GUI.Audio
import LeanGtk.Driver.Run
import LeanGtk.Graphics.Png.Decode

/-!
# `leannes`: the program (GUI_PLAN.md section 4, rows 12 and 13)

The only module of the app with `IO`. It reads the command line, carries out the effects of
`GUI.App` (sound, one folder's names, one file's bytes), hands a link to the desktop, and runs the window on lean-gtk's X11
client. The reference is `main`, `selftest` and the texts of `SRC/NATIVE/window.c`.

It opens the files it is asked for, the sound device, and local connections to the X server. It
opens no other connection, so not the desktop's message bus either. The only other program it
starts is the desktop's own for opening an address, `xdg-open` (`open` on macOS), and only for a link
that the user pressed; what that program and the browser then do is theirs.

## Links

lean-gtk's client without the message bus ignores `Cmd.openURI`. So `program` turns that command into
an effect of its own, `Fx.openLink`, as `window.tcl` starts `xdg-open`. lean-gtk checks the user's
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

/-- What `--help` prints, as in `window.c`. -/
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
Without an open sound device the two effects for sound do nothing. -/
def perform : App.Fx → IO (Option Files.Reply)
  | .shell (.pcm samples) => do Audio.push samples; return none
  | .shell .soundClear => do Audio.clear; return none
  | .files (.list ticket) => return some (.listed ticket (← listFolder ticket.directory))
  | .files (.read grant) => return some (.read grant (← readGame grant.source.path))

/-! ## Links -/

/-- Every address that the window can open: the links of the start screen and the one in About. -/
def links : List String := Start.freeGames.map (·.2) ++ [Start.projectAddress]

/-- Whether an address may be opened: one of `links`, and https. -/
def mayOpen (address : String) : Bool := links.contains address && address.startsWith "https://"

/-- The desktop's program that opens an address, as in `window.tcl`. -/
def opener : String := if System.Platform.isOSX then "/usr/bin/open" else "xdg-open"

/-- A started opener: nothing is written to it or read from it. -/
abbrev Opener := IO.Process.Child { stdin := .null, stdout := .null, stderr := .null }

/-- Start `command` with the address as its one argument, without a shell, in a session of its own,
and do not wait for it: it may be the browser itself, and goes on when the window is closed. If it
cannot be started nothing happens.

`started` holds the openers not yet known to have ended. Each call first asks which have, without
waiting, so that ended ones do not pile up as zombies. A task that waits for each would be simpler,
but Lean may wait for such a task when the program ends. -/
def openAddress (started : IO.Ref (List Opener)) (address : String) (command : String := opener) :
    IO Unit := do
  let running ← (← started.swap []).filterM fun child => do
    try return (← child.tryWait).isNone catch _ => return false
  let new ← try
      let child ← IO.Process.spawn {
        cmd := command, args := #[address], setsid := true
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
def carryOut (started : IO.Ref (List Opener)) : Fx → IO (Option Files.Reply)
  | .app fx => perform fx
  | .openLink address => do openAddress started address; return none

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
  | .app fx => some (.app (.app fx))
  | .task job => some (.task job)
  | .after delay message => some (.after delay message)
  | .clipboardWrite act text => some (.clipboardWrite act text)
  | .clipboardRead reply => some (.clipboardRead reply)
  | .notify act request => some (.notify act request)
  | .removeNotification act id => some (.removeNotification act id)
  | .openDialog act request => some (.openDialog act request)
  | .startDrag act text => some (.startDrag act text)
  | .focus id => some (.focus id)
  | .scrollTo id offset animation => some (.scrollTo id offset animation)
  | .announce text => some (.announce text)
  | .closeWindow => some .closeWindow
  | .quit => some .quit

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
  /-- The size has changed, and the window for it is not yet on the screen. -/
  waiting : Bool := false
  /-- Effects with an answer, kept back until then, in order. -/
  held : List (Cmd App.Msg Fx) := []

/-- The key of the window: on X11 one for each size that is shown. -/
def windowKey (m : App.Model) : WindowKey :=
  if m.shell.backend == .x11 then
    .named s!"size {Shell.shownSize m.shell.size m.choosing}"
  else .main

/-- Whether a command is an effect whose answer matters. -/
def answered : Cmd App.Msg Fx → Bool
  | .app (.app (.files _)) => true
  | _ => false

/-- One message: `App.update`, with its links as effects. When the size changes, the keys are released, as their release goes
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
    credentials := fun _ _ => return (name, token)
    startupFonts := Driver.startupFonts
    display := Driver.Posix.withSocket
    clock := Driver.Posix.now
    entropy := IO.getRandomBytes 16
    read := Driver.Posix.Socket.read
    write := fun socket bytes offset => socket.write bytes offset
    checkedWrite := Driver.Posix.Socket.writeChecked
    poll := Driver.Posix.Socket.poll
    pair := Driver.Posix.Socket.pollPair
    close := Driver.Posix.Socket.close
    peer := fun _ _ => throw (.userError "no second connection")
    jobs := Driver.jobOps effect
    get := jobs.get
    save := jobs.set
    drive := fun initial step => Driver.drive initial step }
  let cfg : X11.Backend.Config μ .default := {
    -- The size is only for a window that does not say its own.
    startup := { title := "", size := ⟨256, 264⟩, screen, icons, scale := some .one, xsettings := true }
    fonts := ← Driver.startupFonts none
    background := .ofRgb 0 0 0
    host, applicationName := "LeanNES" }
  try
    Driver.Posix.withSocket number fun socket =>
      Driver.XHost.run ops socket p cfg name token .ordinary none .display
  finally (← jobs.get).cleanup ops.jobs

/-- Say what went wrong. The exit code is 1. -/
def fail (what : String) : IO UInt32 := do
  IO.eprintln s!"LeanNES: {what}"
  return 1

/-- Open the window and run it until it is closed. The file chooser starts in the folder the
program was started in. -/
def runWindow (game : Option String) : IO UInt32 := do
  try
    let settings : App.Settings := {
      backend := .x11, version, game
      screenHeight := (← screenHeight).getD unknownHeight
      folder := (← IO.currentDir).toString
      soundDevice := ← Audio.openDevice }
    -- An icon that cannot be read is no reason not to start.
    let icons := (iconImages (iconFile ())).toOption.getD #[]
    let started ← IO.mkRef []
    return (← runX11 (program settings) icons App.host (carryOut started)).code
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
    let answer := match ← perform fx with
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
