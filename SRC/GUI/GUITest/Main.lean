import GUI.Main
import GUITest.App
import GUITest.Frames
import GUITest.Start

/-!
# Tests of `GUI.Main`: the program `leannes`

They need no display and open no sound device: no test calls `GUI.Main.runWindow`, `runX11` or
`GUI.Sound.withOutput`. Real files and folders are made in a temporary folder.

`main.sizes` runs `GUI.Main.program` on lean-gtk's runtime for several windows, the one its X11
client uses, with a made-up X server around it: it says of each new window that it is on the screen,
and throws away an answer to a window that is gone, as the client does.

`main.mac` runs `GUI.Main.runMac`, lean-gtk's AppKit loop included, with a made-up `AppKit`. No Mac is
needed.
-/

namespace GUITest.Main

open LeanGtk GUI

/-! ## The command line -/

/-- Row 12: every form of the command line, and what is not understood. -/
def options : Case where
  name := "main.options"
  run := do
    let cases : List (List String × GUI.Main.Command) := [
      ([], .window none), ([""], .window none), (["a b.nes"], .window (some "a b.nes")),
      (["--help"], .help), (["-h"], .help), (["--version"], .version),
      (["--selftest", "g", "5", "o"], .selftest "g" "5" "o"),
      (["--selftest"], .wrong "unknown option"), (["-x"], .wrong "unknown option"),
      (["--selftest", "g", "5"], .wrong "give at most one game file"),
      (["a", "b"], .wrong "give at most one game file"),
      (["--version", "a"], .wrong "give at most one game file")]
    for (args, wanted) in cases do
      check s!"{args} is {repr wanted}, found {repr (GUI.Main.parse args)}"
        (GUI.Main.parse args == wanted)

/-- What a run of the program printed, and its exit code. -/
def outcome (args : List String) : IO (UInt32 × String × String) := do
  let out ← IO.mkRef {}
  let err ← IO.mkRef {}
  let code ← IO.withStdout (.ofBuffer out) <| IO.withStderr (.ofBuffer err) <| GUI.Main.main args
  let text := fun (b : IO.FS.Stream.Buffer) => get "UTF-8" (match String.fromUTF8? b.data with
    | some s => .ok s
    | none => .error "output that is not UTF-8")
  return (code, ← text (← out.get), ← text (← err.get))

/-- Row 12: the texts of `--help` and `--version`, the same as in `window.c`, and the exit codes. -/
def texts : Case where
  name := "main.texts"
  run := do
    let source ← IO.FS.readFile ((← Frames.repository) / "SRC" / "NATIVE" / "window.c")
    let some rest := (source.splitOn "static const char *const USAGE =\n")[1]?
      | throw (IO.userError "no USAGE in window.c")
    let some literal := (rest.splitOn ";\n\n")[0]? | throw (IO.userError "no end of USAGE")
    let theirs := ((literal.replace "\" VERSION \"" "1.0.0").splitOn "\n").map fun line =>
      ((line.trimAscii.toString.drop 1).toString.dropEnd 1).toString.replace "\\n" "\n"
    check "the help text is that of window.c" ("".intercalate theirs == GUI.Main.usage)
    check "the version is that of window.c"
      (source.contains s!"#define VERSION \"{GUI.Main.version}\"")
    check "--help" ((← outcome ["--help"]) == (0, GUI.Main.usage, ""))
    check "--version" ((← outcome ["--version"]) == (0, s!"LeanNES {GUI.Main.version}\n", ""))
    check "an unknown option"
      ((← outcome ["--what"]) == (2, "", s!"LeanNES: unknown option\n\n{GUI.Main.usage}"))

/-- Row 13: the icon built into the program is `assets/icon/leannes.ico`, and its pictures are read. -/
def icon : Case where
  name := "main.icon"
  run := do
    let file ← IO.FS.readBinFile ((← Frames.repository) / "assets" / "icon" / "leannes.ico")
    check "the icon in the program is the icon file" (GUI.Main.iconFile () == file)
    let images ← get "icon" (GUI.Main.iconImages file)
    check s!"its sizes, found {images.map (·.w)}"
      (images.map (fun i => (i.w, i.h)) == #[16, 24, 32, 48, 64, 128].map fun n => (n, n))
    check "a broken file is an error"
      (GUI.Main.iconImages (file.extract 0 3000) matches .error _)

/-! ## Files and folders -/

/-- Row 7: a real folder is listed as `Files.Fx.list` says. -/
def listing : Case where
  name := "main.listing"
  run := IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "a.nes") "a"
    IO.FS.writeFile (dir / "ü – 日本.nes") "b"
    IO.FS.createDir (dir / "folder")
    unless System.Platform.isWindows do
      -- A link to a file, a link to a folder, a broken link, a pipe, a name that is not UTF-8
      -- (macOS refuses that one, with the name in its message).
      let made ← IO.Process.output { cmd := "sh", cwd := dir, args := #["-c",
        "ln -s a.nes link.nes; ln -s folder link; ln -s nowhere broken; mkfifo pipe; \
         touch \"$(printf 'bad\\377.nes')\" 2>/dev/null || true"] }
      check s!"the files are made: {made.stderr}" (made.exitCode == 0)
    let entries ← GUI.Main.listFolder dir.toString
    unless System.Platform.isWindows do
      -- Lean cannot name this file, so it could not remove the folder with it.
      discard <| IO.Process.output { cmd := "sh", cwd := dir, args := #["-c", "rm -f ./bad*"] }
    let some entries := entries | throw (IO.userError "the folder is not listed")
    let kinds := fun (kind : FileChooser.Kind) =>
      ((entries.filter (·.kind == kind)).map (·.name)).qsort (· < ·)
    let links := !System.Platform.isWindows
    check s!"the files, found {kinds .file}"
      (kinds .file == if links then #["a.nes", "link.nes", "ü – 日本.nes"] else #["a.nes", "ü – 日本.nes"])
    check s!"the folders, found {kinds .directory}"
      (kinds .directory == if links then #["folder", "link"] else #["folder"])
    check "a folder that is not there" (← GUI.Main.listFolder (dir / "no").toString).isNone
    check "a file is not a folder" (← GUI.Main.listFolder (dir / "a.nes").toString).isNone

/-- Rows 7 and 8: real files are read as `Files.Fx.read` says. A pipe and a device do not block. -/
def reading : Case where
  name := "main.reading"
  run := IO.FS.withTempDir fun dir => do
    let read := fun (name : String) => GUI.Main.readGame (dir / name).toString
    let refused := fun (name reason : String) => do
      match ← read name with
      | .ok bytes => throw (IO.userError s!"{name}: {bytes.size} bytes are read")
      | .error found => check s!"{name}: \"{reason}\", found \"{found}\"" (found == reason)
    IO.FS.writeBinFile (dir / "game.nes") Frames.testProgram
    check "a file is read whole" ((← read "game.nes").toOption == some Frames.testProgram)
    IO.FS.writeBinFile (dir / "empty.nes") .empty
    check "an empty one too" ((← read "empty.nes").toOption == some .empty)
    refused "missing.nes" "the file does not exist"
    IO.FS.createDir (dir / "folder.nes")
    refused "folder.nes" "this is a folder"
    unless System.Platform.isWindows do
      let made ← IO.Process.output { cmd := "mkfifo", args := #[(dir / "pipe.nes").toString] }
      check "a pipe is made" (made.exitCode == 0)
      refused "pipe.nes" "this is not an ordinary file"
      check "a device is refused" ((← GUI.Main.readGame "/dev/zero") matches .error _)
    -- Longer than allowed, by a megabyte: one byte more than the limit is read.
    IO.FS.withFile (dir / "long.nes") .write fun file => do
      let piece := ByteArray.mk (Array.replicate 1048576 0)
      for _ in [0:17] do file.write piece
    let long ← read "long.nes"
    check "of a long file one byte too many is read"
      (long.toOption.map (·.size) == some (Files.maxBytes + 1))
    match Files.loadBytes long with
    | .ok _ => throw (IO.userError "the long file is loaded")
    | .error reason => check s!"and it is refused as too large, found {reason}" (reason == Files.tooLarge)

/-! ## `--selftest` -/

/-- Row 12: `--selftest` writes the picture that `Play.frame` makes, and counts its sound; its
failures have a reason and the exit code 1. -/
def selftest : Case where
  name := "main.selftest"
  run := IO.FS.withTempDir fun dir => do
    let game := (dir / "test.nes").toString
    let out := (dir / "out.ppm").toString
    IO.FS.writeBinFile game Frames.testProgram
    let frames := 120
    let (session, sound) := Frames.runDirect (← get "game" (Play.load Frames.testProgram))
      (.replicate frames 0)
    let samples := (List.range (sound.size / 2)).map fun k =>
      sound[2 * k]! != 0 || sound[2 * k + 1]! != 0
    let line := s!"selftest: {frames} frames, {samples.length} sound samples, \
      {samples.countP id} of them not silent\n"
    let found ← outcome ["--selftest", game, toString frames, out]
    check s!"\"{line}\", found {found}" (found == (0, line, ""))
    check "the picture is that of Play.frame"
      ((← IO.FS.readBinFile out) == Nes.Frontend.ppm session.rgb 256 240)
    IO.FS.writeFile (dir / "bad.nes") "no game"
    for (args, reason) in [
        ([(dir / "no.nes").toString, "5", out], "the file does not exist"),
        ([(dir / "bad.nes").toString, "5", out], "not an iNES file"),
        ([game, "many", out], "the number of frames is not a whole number"),
        ([game, "1", (dir / "no" / "out.ppm").toString], "cannot write the picture")] do
      let (code, said, wrong) ← outcome ("--selftest" :: args)
      check s!"{args}: exit code 1 and \"{reason}\", found {code} and \"{wrong}\""
        (code == 1 && said.isEmpty && wrong.startsWith "LeanNES: selftest: " && wrong.contains reason)

/-! ## A window for each size -/

/-- The app on the runtime for several windows. -/
structure Running where
  round : Headless.Multi.Round GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply .default
  /-- How many windows were opened. -/
  opened : Nat := 0
  /-- Answers that came for a window that was gone. -/
  lost : Nat := 0
  exit : Option UInt32 := none

/-- The program of this test. -/
def program (folder : String) : Program GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply :=
  GUI.Main.program { folder, version := "1.2.3" }

mutual

/-- What the X server and the effect handler do after an input. -/
partial def settle (p : Program GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply) (r : Running) :
    IO Running := do
  let mut r := r
  for step in r.round.steps do
    if let some e := step.output.errors[0]? then throw (IO.userError s!"runtime error: {e}")
    if let some code := step.output.exit then r := { r with exit := some code }
    for (owner, id, fx) in step.output.effects do
      let .app fx := fx | throw (IO.userError "a link is opened")
      let reply ← GUI.Main.perform GUI.Sound.silent .none fx
      if r.round.machine.state.roster.live owner then
        r ← send p r (match reply with
          | some reply => .effectDone owner id reply
          | none => .acknowledge owner id)
      else if reply.isSome then r := { r with lost := r.lost + 1 }
    for owner in step.output.added do
      r := { r with opened := r.opened + 1 }
      if r.round.machine.state.roster.live owner then
        r ← send p r (.native owner (.window .mapped))
  return r

/-- One input and everything that follows. -/
partial def send (p : Program GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply) (r : Running)
    (input : Windows.Input App.Msg Files.Reply) : IO Running := do
  settle p { r with round := ← get "input" (Headless.Multi.send p r.round input) }

end

/-- The one window that is open. -/
def window (r : Running) : IO WindowRoster.Owner := do
  let [owner] := r.round.machine.state.roster.owners | throw (IO.userError "not one window")
  return owner

/-- Row 1 on X11, and row 7 with a real folder at size 1: each size has its own window; the old one
goes, the program goes on, and the keys are released. The chooser, which needs size 2, gets its
folder, and the game chosen in it starts, though the window changes between question and answer. -/
def sizes : Case where
  name := "main.sizes"
  run := IO.FS.withTempDir fun dir => do
    IO.FS.writeBinFile (dir / "test.nes") Pace.game
    let p := program dir.toString
    let cfg : Runtime.Config App.Msg .default := {
      context := { fonts := (← App.fonts), constraints := .tight ⟨256, 264⟩ }
      target := { w := 256, h := 264 }, host := GUI.App.host }
    let mut r ← settle p { round := ← get "start" (Headless.Multi.start p cfg) }
    let model := fun (r : Running) => r.round.machine.state.model
    let looks := fun (what : String) (n : Nat) (r : Running) => do
      let owner ← window r
      let s ← get "surface" (r.round.surface owner.key)
      check s!"{what}: a window of size {n}, found {s.w} by {s.h}"
        (s.w == 256 * n && s.h == 240 * n + 24)
      check s!"{what}: nothing waits, no answer is lost, the program runs"
        (!(model r).waiting && (model r).held.isEmpty && r.lost == 0 && r.exit.isNone)
    looks "at first" 1 r
    let tell := fun (r : Running) (msg : App.Msg) => do
      send p r (.service (← window r) msg)
    let first ← window r
    r ← tell r (.files .open)
    looks "the chooser" 2 r
    check "in another window" ((← window r) != first && r.opened == 2)
    let .choosing chooser := (model r).app.files.panel | throw (IO.userError "no chooser")
    check s!"the chooser shows the folder, found {repr chooser.listing}"
      (chooser.listing == .ready #[⟨"test.nes", .file⟩])
    r ← tell r (.files (.choose (.user chooser.ticket (.select "test.nes"))))
    r ← tell r (.files (.choose (.user chooser.ticket (.confirm "test.nes"))))
    looks "the game" 1 r
    check "it is loaded" ((model r).app.shell.title == "LeanNES – test" && r.opened == 3)
    r ← send p r (.native (← window r) (App.keyEvent .left true))
    check "Left is held" ((model r).app.shell.pad.pressed != 0)
    r ← tell r (.menus (.choose (.size 2)))
    looks "View > Size 2" 2 r
    check "the key is released" ((model r).app.shell.pad.pressed == 0)
    let same ← window r
    r ← tell r (.menus (.choose (.size 2)))
    check "the same size keeps the window" ((← window r) == same)
    let ran := (model r).app.shell.game.map (·.session.nes.clkCpu)
    for k in [1, 2, 3] do r ← send p r (.clock (k * Pace.period))
    check "the game runs in the new window"
      ((model r).app.shell.game.map (·.session.nes.clkCpu) != ran)
    r ← send p r (.native (← window r) (.window .closeRequested))
    check s!"closing the window ends the program, found {r.exit}" (r.exit == some 0)

/-! ## A window for each size on the Mac -/

/-- A made-up AppKit, with a clock that only waiting moves. -/
structure Desk where
  now : Nat := 0
  /-- Input records that wait. -/
  records : List ByteArray := []
  /-- Every window so far: width, height, title, and how many pictures it was given. -/
  windows : Array (Nat × Nat × String × Nat) := #[]
  /-- A window is open. -/
  opened : Bool := false
  /-- What the window shows: RGBA from `present`, BGRA from a surface. -/
  picture : ByteArray := .empty
  /-- The surfaces, each with its width, height and BGRA bytes, and the one that is shown. -/
  surfaces : Array (Nat × Nat × ByteArray) := #[]
  shown : Option Nat := none

/-- An input record of lean-gtk's `lgtk_appkit.h`: `fields` are its first numbers. -/
def record (fields : List UInt32) : ByteArray :=
  let bytes := fields.foldl (init := ByteArray.empty) fun b n =>
    (((b.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8
  bytes ++ ⟨.replicate (128 - bytes.size) 0⟩

/-- The record of a window of this size in points, on a Retina screen. -/
def geometry (width height : UInt32) : ByteArray :=
  record [1, 0, 0, 0, 64 * width, 64 * height, 0, 0, 128]

/-- A picture of this size comes to the window. The user closes the fourth window after its third. -/
def Desk.show (desk : IO.Ref Desk) (w h : Nat) (pixels : ByteArray) : IO Unit := do
  let d ← desk.get
  let some (width, height, title, pictures) := d.windows.back?
    | throw (IO.userError "a picture without a window")
  -- Only the start screen, whose window has no game in its title, uses the screen's own pixels.
  let scale := if title == "LeanNES" then 2 else 1
  check s!"{scale} pixels a point in \"{title}\", found {w} by {h} in {width} by {height}"
    (w == scale * width && h == scale * height && pixels.size == 4 * w * h)
  let close := d.windows.size == 4 && pictures == 2
  desk.set { d with
    picture := pixels, windows := d.windows.pop.push (width, height, title, pictures + 1)
    records := d.records ++ if close then [record [4]] else [] }

/-- Made-up surfaces, with the rules of lean-gtk's `lgtk_appkit.h`: a new one holds noise, and the one
that is shown is in use and may not be written. -/
def surfaces (desk : IO.Ref Desk) : Mac.Surfaces.Ops IO where
  inUse := return ((← desk.get).shown.elim 0 fun k => 1 <<< k.toUInt32)
  create slot w h := do
    let d ← desk.get
    check "surfaces are made in order, three at most" (slot.toNat == d.surfaces.size && slot < 3)
    let noise := ByteArray.mk (.replicate (4 * w.toNat * h.toNat) 0x5a)
    desk.set { d with surfaces := d.surfaces.push (w.toNat, h.toNat, noise) }
    return 0
  write slot row bytes := do
    let d ← desk.get
    check "the shown surface is not written" (d.shown != some slot.toNat)
    let some (w, h, old) := d.surfaces[slot.toNat]? | return 2
    let start := 4 * w * row.toNat
    check "whole rows inside the surface" (bytes.size % (4 * w) == 0 && start + bytes.size ≤ old.size)
    let new := old.extract 0 start ++ bytes ++ old.extract (start + bytes.size) old.size
    desk.set { d with surfaces := d.surfaces.set! slot.toNat (w, h, new) }
    return 0
  assign slot := do
    let some (w, h, bytes) := (← desk.get).surfaces[slot.toNat]? | return 2
    desk.modify ({ · with shown := some slot.toNat })
    Desk.show desk w h bytes
    return 0
  clear := desk.modify ({ · with surfaces := #[], shown := none })

/-- The made-up AppKit, with surfaces. -/
def appKit (desk : IO.Ref Desk) : GUI.Main.AppKit where
  now := return (← desk.get).now
  openWindow w h title := do
    check "one window at a time" (!(← desk.get).opened)
    desk.modify fun d => { d with
      opened := true, surfaces := #[], shown := none, windows := d.windows.push (w.toNat, h.toNat, title, 0)
      records := [geometry w h, record [2], record [5]] }
  configure := fun _ => pure ()
  closeWindow := do
    check "an open window is closed" (← desk.get).opened
    desk.modify ({ · with opened := false, records := [] })
  next ms := do
    let d ← desk.get
    match d.records with
    | first :: rest => desk.set { d with records := rest }; return some first
    | [] => desk.set { d with now := d.now + min (ms.toNat * 1000000) Pace.period }; return none
  present _ _ _ := throw (IO.userError "a picture goes around the surfaces")
  readback _ _ _ := return (← desk.get).picture
  service _ _ := throw (IO.userError "no service is asked for")
  transfer _ _ _ _ _ := throw (IO.userError "no transfer is asked for")
  publish _ _ := throw (IO.userError "no accessibility is asked for")
  surfaces := some (surfaces desk)

/-- The app, with a user who changes between the sizes 1 and 2 every tenth of a second. -/
def resizing (p : Program GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply) :
    Program GUI.Main.Model App.Msg GUI.Main.Fx Files.Reply :=
  { p with subscriptions := fun m =>
      let next := GUI.Menus.Action.size (3 - m.app.shell.size)
      .every 100000000 (.menus (.choose next)) :: p.subscriptions m }

/-- Row 1 on the Mac: each size, and each title, has its own window. The game goes on in the next
window where it was: the sound of all windows together is that of `Play.frame`. On a Retina screen too
a point is one pixel while a game runs; the start screen has two. Closing the window ends the program. -/
def mac : Case where
  name := "main.mac"
  run := IO.FS.withTempDir fun dir => do
    let sized := GUI.Main.onePixelAPoint (geometry 256 240)
    let decoded ← get "geometry" (Mac.Event.decode .default sized)
    check "a point is one pixel" (decoded.scale == some .one)
    check "and the size stays" (decoded.raw == .window (.resized (GUI.Shell.windowSize 1)))
    let key := record [14, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 'x'.toNat.toUInt32]
    check "another record stays" (GUI.Main.onePixelAPoint key == key)
    let game := (dir / "test.nes").toString
    IO.FS.writeBinFile game Frames.movingProgram
    let p := resizing (GUI.Main.program { backend := .mac, version := "1.2.3", game := some game })
    let desk ← IO.mkRef {}
    let sound ← IO.mkRef ByteArray.empty
    let effect : GUI.Main.Fx → IO (Option Files.Reply) := fun
      | .app (.shell (.pcm bytes)) => do sound.modify (· ++ bytes); return none
      | .app fx => GUI.Main.perform GUI.Sound.silent .none fx
      | .openLink _ => throw (IO.userError "a link is opened")
    let stats ← GUI.Main.runMac (appKit desk) p (GUI.Main.windowKey ·.app) GUI.Main.restartClock
      (GUI.Main.still ·.app) GUI.App.host effect (readBack := true)
    let desk ← desk.get
    let found := desk.windows.map fun (w, h, title, _) => (w, h, title)
    let title := "LeanNES – test"
    check s!"four windows, found {found}"
      (found == #[(256, 240, "LeanNES"), (256, 240, title), (512, 480, title), (256, 240, title)])
    let pictures := desk.windows.foldl (fun n (_, _, _, k) => n + k) 0
    check s!"each picture is shown in a surface and read back, found {repr stats}"
      (stats.frames == pictures && stats.checked == pictures && stats.surfaces == pictures &&
        stats.reused > 0 && stats.refused == 0 && stats.code == 0 && !desk.opened)
    let mut session ← get "game" (Play.load Frames.movingProgram)
    let mut wanted := ByteArray.empty
    let mut frames := 0
    let sound ← sound.get
    while wanted.size < sound.size do
      session := Play.frame session 0
      wanted := wanted ++ session.ds.out
      frames := frames + 1
    check s!"the game goes on, {frames} frames" (frames > 8 && wanted == sound)

/-! ## Links -/

/-- `GUI.Main.program` on the headless runtime, in one window. -/
abbrev Machine := Headless.Machine GUI.Main.Model App.Msg GUI.Main.Fx .default

/-- Send inputs one after another, and acknowledge every effect. Returns the addresses to open, in
order. Any other effect, and a link that still goes to lean-gtk, fails the test. -/
partial def linksOf (m : Machine) (inputs : List (HostInput App.Msg Files.Reply)) :
    IO (Machine × List String) := do
  let mut now := m
  let mut opened := []
  for input in inputs do
    now ← get "input" (Headless.send (program "/") now input)
    for step in now.steps do
      if let some e := step.output.errors.head? then throw (IO.userError s!"runtime error: {e}")
      for record in step.output.records do
        if record.request matches .privileged .. then
          throw (IO.userError "a privileged command goes to lean-gtk")
      for (id, fx) in step.output.effects do
        let .openLink address := fx | throw (IO.userError "an effect that is no link")
        let (next, more) ← linksOf now [.acknowledge id]
        now := next
        opened := opened ++ [address] ++ more
  return (now, opened)

/-- Rows 6 and 11: through the whole program each link, pressed with the pointer and with the
keyboard, asks once for its own address, and nothing else does. -/
def links : Case where
  name := "main.links"
  run := do
    let cfg : Runtime.Config App.Msg .default := {
      context := { fonts := (← App.fonts), constraints := .tight ⟨256, 264⟩ }
      target := { w := 256, h := 264 }, host := GUI.App.host }
    let m ← get "start" (Headless.start (program "/") cfg)
    let native := List.map (HostInput.native (μ := App.Msg) (ρ := Files.Reply))
    let press := fun (m : Machine) (name address : String) => do
      let some root := m.state.host.route.root | throw (IO.userError "nothing is presented")
      let some t := (App.nodes root).find? fun t => App.words t == name && t.source.kind == .button
        | throw (IO.userError s!"no link \"{name}\"")
      let f := t.visibleFrame
      let p : Point := ⟨⟨(f.x0.units + f.x1.units) / 2⟩, ⟨(f.y0.units + f.y1.units) / 2⟩⟩
      let (m, opened) ← linksOf m (native (Start.click p))
      check s!"a click on \"{name}\" opens {address} once, found {opened}" (opened == [address])
      -- The click has given the link the keyboard focus.
      let (m, opened) ← linksOf m (native [App.keyEvent .enter true, App.keyEvent .enter false])
      check s!"and so does Enter, found {opened}" (opened == [address])
      let (m, opened) ← linksOf m (native (Start.click ⟨1, 263⟩))
      check s!"a click beside it opens nothing, found {opened}" opened.isEmpty
      return m
    let mut m := m
    for (name, address) in GUI.Start.freeGames do m ← press m name address
    let (about, _) ← linksOf m [.retry [{ message := .menus (.choose .about) }]]
    discard <| press about GUI.Start.projectAddress GUI.Start.projectAddress

/-- What `GUI.Main.update` does with a pending link to `address` when this event arrives. -/
def asked (address : String) (event : RawEvent) (token : UserActivation) :
    List (Cmd App.Msg GUI.Main.Fx) :=
  let (app, _) := GUI.App.update (.start (.press (.link address)))
    (GUI.App.init { version := "1.2.3" }).1
  (GUI.Main.update (.start (.gesture { raw := event } token)) { app }).2

/-- Row 6: an address that is not one of the app's own, or a link without the gesture that pressed
it, is dropped. No other command changes. -/
def refusedLinks : Case where
  name := "main.refusedLinks"
  run := do
    let up : RawEvent := .pointer { action := .up 1, position := ⟨1, 1⟩ }
    -- Only lean-gtk makes tokens, one for each real event.
    let (state, first) := Activation.State.initial.observe { raw := up }
    let (some act, some other) := (first, (state.observe { raw := up }).2)
      | throw (IO.userError "no tokens")
    let known := GUI.Start.projectAddress
    check "the app has four addresses, and may open them"
      (GUI.Main.links.length == 4 && GUI.Main.links.all GUI.Main.mayOpen)
    check "a known address is opened"
      (asked known up act matches [.app (.openLink _)])
    for address in ["https://example.invalid/", known ++ "/", "http" ++ (known.drop 5).toString,
        "file:///etc/passwd", "--help", ""] do
      check s!"\"{address}\" is refused" (asked address up act).isEmpty
    check "a press of the button is not the gesture"
      (asked known (.pointer { action := .down 1, position := ⟨1, 1⟩ }) act).isEmpty
    let link : Cmd App.Msg App.Fx := .openURI act known
    check "a link without a gesture is dropped" (GUI.Main.translate none link).isNone
    check "and one with the token of another" (GUI.Main.translate (some other) link).isNone
    let same := fun (cmd : Cmd App.Msg App.Fx) => GUI.Main.translate none cmd
    check "no other command changes"
      (same .quit matches some .quit && same .closeWindow matches some .closeWindow &&
        same (.app (.shell .soundClear)) matches some (.app (.app (.shell .soundClear))) &&
        same (.announce "a") matches some (.announce "a") &&
        same (.clipboardWrite act "a") matches some (.clipboardWrite _ "a"))

/-- Row 6: starting the opener, with stand-ins for it: it gets the address as one argument, is not
waited for, and is forgotten when it has ended; one that is missing or fails does no harm. -/
def opener : Case where
  name := "main.opener"
  run := do
    unless System.Platform.isWindows do
      IO.FS.withTempDir fun dir => do
        let started ← IO.mkRef []
        let start := fun (address command : String) => GUI.Main.openAddress started address command
        -- `mkdir` makes a folder of the name it is given: no word is split, nothing is expanded.
        let folder := dir / "a b; $HOME & 'c'"
        start folder.toString "mkdir"
        let wait := fun (what : String) (done : IO Bool) => do
          for _ in [0:300] do
            if ← done then return
            IO.sleep 10
          throw (IO.userError s!"expected within three seconds: {what}")
        wait "the opener gets the address as one argument" folder.isDir
        check "and nothing else is made" ((← dir.readDir).size == 1)
        start "x" "leannes-no-such-program"
        start "x" "false"
        start "x" "true"
        let before ← IO.monoMsNow
        start "2" "sleep"
        check "nobody waits for the opener" ((← IO.monoMsNow) - before < 1500)
        IO.sleep 200
        start "x" "leannes-no-such-program"
        IO.sleep 200
        start "0" "sleep"
        check "the ended ones are forgotten, the running one is not" ((← started.get).length == 2)

end GUITest.Main
