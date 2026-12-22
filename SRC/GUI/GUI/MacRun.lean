import GUI.Mac
import GUI.Measure

/-!
# LeanNES in a native Mac window (GUI_PLAN.md, phase W4)

The program of `leannes-mac`, which `macos-build.sh` builds. The window itself is `GUI.Mac.runOnMac`;
this module gives it lean-gtk's native functions, and the command line of the Mac program: that of
`GUI.Measure.main`, with the window and `--measure` on AppKit instead of X11, and `--check-window`.

**Only the root `apps/LeannesMac.lean` may import this module.** The functions declared here are C
functions of lean-gtk's `c/macos/lgtk_appkit_lean.c`, which only `leannes-mac` is linked with; every
other program that imported it would not link. `LeanGtk.Driver.Mac` declares the same functions, but
privately, and its `run` leaves no place for `Main.onePixelAPoint`. A new pin of lean-gtk must
compare the two.

## The size at the start

lean-gtk does not say how high the screen is. The window therefore starts at size 1, which fits
every screen.

## `--check-window <folder> [<game.nes>]`

A check for developers, not in `--help`. It opens the app, with the sound device, stays a second at each of the
sizes 1 to 4, and quits. Every picture is read back from the window and compared with what was drawn.
AppKit must also have taken a menu bar for each window; that it looks right, and what a choice in it
does, is not checked. The last picture of window `k` is written to `<folder>/window-<k>.ppm`, and one line
for each window and one for the whole is printed. -/

namespace GUI.MacRun

open LeanGtk

@[extern "lgtk_mac_lean_now"] private opaque now : IO Nat
@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_present"]
private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_service"]
private opaque service (revision : UInt64) (rows : @& Mac.Service.Rows) : IO Unit
@[extern "lgtk_mac_lean_transfer"]
private opaque transfer (op : UInt32) (serial expiry : UInt64) (data : @& ByteArray) (cap : UInt32) :
  IO ByteArray
@[extern "lgtk_mac_lean_ax"]
private opaque publish (revision : UInt64) (rows : @& Mac.Ax.Rows) : IO Unit

/-- The real AppKit. -/
def appKit : Main.AppKit :=
  { now, openWindow, closeWindow, next, present, readback, service, transfer, publish }

/-- What the app is started with. No height of the screen is given, which means size 1. -/
def settings (game : Option String) (soundDevice : Bool) : IO App.Settings :=
  return { backend := .mac, version := Main.version, game, soundDevice
           folder := (← IO.currentDir).toString }

/-- Open the window and run it until it is closed. -/
def runWindow (game : Option String) : IO UInt32 := do
  try
    let settings ← settings game (← Audio.openDevice)
    let started ← IO.mkRef []
    return (← Mac.runOnMac appKit (Main.program settings) (Main.carryOut started)).code
  catch e => Main.fail (toString e)

/-! ## `--measure` -/

/-- `Measure.measureApp` on AppKit. -/
def measureApp (game : String) (size seconds : Nat) : IO Measure.Summary := do
  discard <| Measure.load game
  let settings ← settings (some game) false
  let watch ← IO.mkRef {}
  let started ← IO.mkRef []
  -- The times of the first and the latest picture.
  let shown : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
  let kit := { appKit with present := fun w h pixels => do
    appKit.present w h pixels
    let time ← IO.monoNanosNow
    shown.modify fun times => some ((times.elim time (·.1)), time) }
  let stats ← Main.runMac kit (Measure.program (Main.program settings) size)
    (Main.windowKey ·.main.app) (fun m => { m with main := Main.restartClock m.main }) App.host
    (Measure.perform (Main.carryOut started) watch (seconds * 1000000000))
  let watch ← watch.get
  if watch.elapsed == 0 then throw (.userError "the window was closed before two frames were run")
  let (first, last) := (← shown.get).getD (0, 0)
  return Measure.summary size watch stats.frames (last - first)

/-! ## `--check-window` -/

/-- One window of the check. -/
structure Seen where
  width : UInt32
  height : UInt32
  title : String
  /-- Pictures shown, and the last one as it was read back, with its size. -/
  pictures : Nat := 0
  last : UInt32 × UInt32 × ByteArray := (0, 0, .empty)
  /-- Menu bars given to AppKit, and the headings of the last one. -/
  menus : Nat := 0
  headings : List String := []

/-- RGBA as packed RGB. -/
def rgbOf (rgba : ByteArray) : ByteArray :=
  (rgba.size / 4).fold (init := ByteArray.emptyWithCapacity (3 * (rgba.size / 4))) fun i _ rgb =>
    ((rgb.push rgba[4 * i]!).push rgba[4 * i + 1]!).push rgba[4 * i + 2]!

/-- The app, which chooses the next size a second after each window has opened, and quits after 4. -/
def touring (p : Program Main.Model App.Msg Main.Fx Files.Reply) :
    Program Main.Model App.Msg Main.Fx Files.Reply :=
  { p with subscriptions := fun m =>
      let size := m.app.shell.size
      let action := if size < 4 then .size (size + 1) else .quit
      .every 1000000000 (.menus (.choose action)) :: p.subscriptions m }

/-- Run the check. The exit code is 1 when something fails. -/
def checkWindow (folder : String) (game : Option String) : IO UInt32 := do
  try
    let sound ← Audio.openDevice
    let settings ← settings game sound
    let started ← IO.mkRef []
    let seen : IO.Ref (Array Seen) ← IO.mkRef #[]
    let samples ← IO.mkRef 0
    let change := fun (f : Seen → Seen) => seen.modify fun all => all.modify (all.size - 1) f
    let kit := { appKit with
      openWindow := fun width height title => do
        appKit.openWindow width height title
        seen.modify (·.push { width, height, title })
      present := fun w h pixels => do
        appKit.present w h pixels
        change fun s => { s with pictures := s.pictures + 1 }
      readback := fun w h budget => do
        let bytes ← appKit.readback w h budget
        change fun s => { s with last := (w, h, bytes) }
        return bytes
      service := fun number rows => do
        appKit.service number rows
        change fun s => { s with menus := s.menus + 1, headings := (rows.map (·.1)).toList } }
    let effect := fun (fx : Main.Fx) => do
      if let .app (.shell (.pcm bytes)) := fx then samples.modify (· + bytes.size / 2)
      Main.carryOut started fx
    let stats ← Mac.runOnMac kit (touring (Main.program settings)) effect (readBack := true)
    let mut k := 0
    for s in ← seen.get do
      k := k + 1
      let (w, h, bytes) := s.last
      IO.FS.writeBinFile (System.FilePath.mk folder / s!"window-{k}.ppm")
        (Nes.Frontend.ppm (rgbOf bytes) w.toNat h.toNat)
      IO.println s!"window {k}: {s.width}x{s.height} \"{s.title}\" pictures={s.pictures} \
        menus={s.menus} {s.headings}"
    IO.println s!"check: windows={k} pictures={stats.frames} read_back={stats.checked} \
      sound={if sound then "ready" else "none"} samples={← samples.get} code={stats.code}"
    unless stats.checked == stats.frames do throw (.userError "not every picture was read back")
    if (← seen.get).any (·.menus == 0) then throw (.userError "a window had no menu bar")
    return stats.code
  catch e => Main.fail s!"check-window: {e}"

/-- LeanNES on the Mac. Returns the exit code, as `GUI.Main.main`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-window", folder] => checkWindow folder none
  | ["--check-window", folder, game] => checkWindow folder (some game)
  | _ =>
    match Measure.parse args with
    | some (.ok (.app game size seconds)) =>
      try IO.println (← measureApp game size seconds).line; return 0
      catch e => Main.fail s!"measure: {e}"
    | some _ => Measure.main args
    | none =>
      match Main.parse args with
      | .window game => runWindow game
      | _ => Main.main args

end GUI.MacRun
