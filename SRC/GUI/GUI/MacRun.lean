import GUI.Mac
import GUI.Measure
import LeanGtk.Driver.MacAudio

/-!
# LeanNES in a native Mac window (GUI_PLAN.md, phase W4)

The program of `leannes-mac`, which `macos-build.sh` builds. The window itself is `GUI.Mac.runOnMac`;
this module gives it lean-gtk's native functions, and the command line of the Mac program: that of
`GUI.Measure.main`, with the window and `--measure` on AppKit instead of X11, and `--check-window`.

**Only the root `apps/LeannesMac.lean` may import this module.** The functions declared here, and those of
`LeanGtk.Driver.MacAudio` for the sound, are C functions of lean-gtk's `c/macos/`, which only
`leannes-mac` is linked with; every other program that imported it would not link. `LeanGtk.Driver.Mac` declares the same functions, but
privately, and its `run` leaves no place for what `Main.runMac` puts between lean-gtk and AppKit. **A new pin
of lean-gtk must compare the two by hand**: nothing notices when a C function has got another argument. The functions named `gui_mac_` are our own, from
`c/gui_mac.m`; `gui_mac_picture` relies on how `lgtk_appkit.m` builds its window.

## The size at the start

The largest size up to 3 whose window fits between the menu bar and the Dock. lean-gtk does not say how
high the screen is, so `gui_mac_usable_height` asks AppKit. If there is no answer the window starts at size 1.

## `--check-window <folder> [<game.nes>]`

A check for developers, not in `--help`. It opens the app, with the sound device, stays a second at each of the
sizes 1 to 4, opens the panel of File > Open Game for a second, and quits. Every picture is read back from the window and compared with what was drawn.
AppKit must also have taken a menu bar for each window, and enlarge its picture in squares; that the menu looks right, and what a choice in it
does, is not checked. With a sound device every sample of the game must have been taken by the stream, and
some by the device. The last picture of window `k` is written to `<folder>/window-<k>.ppm`, and one line
for each window and one for the whole is printed. -/

namespace GUI.MacRun

open LeanGtk

@[extern "lgtk_mac_lean_now"] private opaque now : IO Nat
@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) (about : Bool) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_configure"]
private opaque configure (title : @& String) (minW minH maxW maxH : UInt32) : IO Unit
@[extern "lgtk_mac_lean_drag_answer"] private opaque answerDrag (takes : Bool) : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_present"]
private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_surface_busy"] private opaque surfacesInUse : IO UInt32
@[extern "lgtk_mac_lean_surface_create"] private opaque createSurface (slot w h : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_write"]
private opaque writeSurface (slot row : UInt32) (rows : @& ByteArray) : IO UInt32
@[extern "lgtk_mac_lean_surface_show"] private opaque showSurface (slot : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_clear"] private opaque clearSurfaces : IO Unit
@[extern "lgtk_mac_lean_service"]
private opaque service (revision : UInt64) (rows : @& Mac.Service.Rows) : IO Unit
@[extern "lgtk_mac_lean_transfer"]
private opaque transfer (op : UInt32) (serial expiry : UInt64) (data : @& ByteArray) (cap : UInt32) :
  IO ByteArray
@[extern "lgtk_mac_lean_ax"]
private opaque publish (revision : UInt64) (rows : @& Mac.Ax.Rows) : IO Unit

@[extern "gui_mac_usable_height"] private opaque usableHeight : IO UInt32
@[extern "gui_mac_picture"] private opaque setPicture : IO Bool
@[extern "gui_mac_dialog_open"]
private opaque openDialog (number : UInt32) (title folder : @& String) : IO Unit
@[extern "gui_mac_dialog_state"] private opaque dialogState (number : UInt32) : IO UInt32
@[extern "gui_mac_dialog_path"] private opaque dialogPath : IO String
@[extern "gui_mac_dialog_close"] private opaque closeDialog : IO Unit
@[extern "gui_mac_interactive"] private opaque interactive : IO Unit

/-- AppKit's open panel, a sheet on the window, for files that end in `.nes`. A program that the Finder starts is
in the folder "/", which says nothing: then the panel opens where macOS remembers it was last. -/
def dialog : Dialog where
  ask number folder := openDialog number.toUInt32 Dialog.title (if folder == "/" then "" else folder)
  look number := do
    match ← dialogState number.toUInt32 with
    | 0 => return .open
    | 1 => return .chosen (← dialogPath)
    | 2 => return .cancelled
    | _ => return .unavailable
  close := closeDialog

/-- The real AppKit, with a window whose picture is enlarged in squares, not smoothly, and is shown without
a conversion of its colours; if that cannot be had the picture is only less sharp and slower. With the first
window the program also asks macOS not to slow it down in the background (`gui_mac_interactive`). -/
def appKit : Main.AppKit := {
  now, next, present, readback, service, transfer, publish
  -- A panel does not outlive its window.
  closeWindow := do closeDialog; closeWindow
  openWindow := fun w h title => do
    interactive
    -- `Mac.services` has a message for About.
    openWindow w h title true
    discard setPicture
  configure := fun s => configure s.title s.least.1 s.least.2 s.most.1 s.most.2
  dragAnswer := some answerDrag
  surfaces := some {
    inUse := surfacesInUse, create := createSurface, write := writeSurface, assign := showSurface
    clear := clearSurfaces } }

/-- What the app is started with. -/
def settings (game : Option String) (soundDevice : Bool) : IO App.Settings :=
  return { backend := .mac, version := Main.version, game, soundDevice, systemDialog := true
           screenHeight := Mac.screenHeight (← usableHeight).toNat
           folder := (← IO.currentDir).toString }

/-- Open the window and run it until it is closed. -/
def runWindow (game : Option String) : IO UInt32 := do
  try
    Sound.withOutput Driver.MacAudio.withSession fun output => do
      let settings ← settings game output.ready
      let started ← IO.mkRef []
      return (← Mac.runOnMac appKit (Main.program settings) (Main.carryOut output started dialog)).code
  catch e => Main.fail (toString e)

/-! ## `--measure` -/

/-- `Measure.measureApp` on AppKit: the app as `runWindow` runs it, with the menu bar around
it, but without a sound device. -/
def measureApp (game : String) (size seconds : Nat) : IO Measure.Summary := do
  discard <| Measure.load game
  let settings ← settings (some game) false
  let watch ← IO.mkRef {}
  let started ← IO.mkRef []
  -- The times of the first and the latest picture.
  let shown : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
  let kit := appKit.watched fun _ => do
    let time ← IO.monoNanosNow
    shown.modify fun times => some ((times.elim time (·.1)), time)
  let p := Measure.sized (Main.program settings) size
  let stats ← Main.runMac kit (Measure.program p (·.app))
    (Main.windowKey ·.main.app) (fun ⟨main, tally⟩ => ⟨Main.restartClock main, tally⟩)
    (Main.still ·.main.app) App.host
    (Measure.perform (Main.carryOut Sound.silent started .none) watch (seconds * 1000000000))
    { menu := Mac.services.menu.map fun table m => table (m.map (·.main))
      title := Mac.services.title, about := Mac.services.about }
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
  /-- Its picture is enlarged in squares. -/
  squares : Bool
  /-- Pictures shown, how many of them through a surface, and whether the last one was. -/
  pictures : Nat := 0
  surfaces : Nat := 0
  surface : Bool := false
  /-- The last picture as it was read back, with its size: BGRA if it was a surface, otherwise RGBA. -/
  last : UInt32 × UInt32 × ByteArray := (0, 0, .empty)
  /-- Menu bars given to AppKit, and the headings of the last one. -/
  menus : Nat := 0
  headings : List String := []

/-- RGBA as packed RGB. -/
def rgbOf (rgba : ByteArray) : ByteArray :=
  (rgba.size / 4).fold (init := ByteArray.emptyWithCapacity (3 * (rgba.size / 4))) fun i _ rgb =>
    ((rgb.push rgba[4 * i]!).push rgba[4 * i + 1]!).push rgba[4 * i + 2]!

/-- The app, which chooses the next size a second after each window has opened, after size 4 chooses Open Game
as the menu does, and quits a second later with the panel open. `files` is the number of files named at the
start: the panel is the next request. -/
def touring (files : Nat) (p : Program Main.Model App.Msg Main.Fx Files.Reply) :
    Program Main.Model App.Msg Main.Fx Files.Reply :=
  { p with subscriptions := fun m =>
      let size := m.app.shell.size
      let action := if size < 4 then .size (size + 1) else
        if m.app.files.next == files then .openGame else .quit
      .every 1000000000 (.menus (.choose action)) :: p.subscriptions m }

/-- Run the check. The exit code is 1 when something fails. -/
def checkWindow (folder : String) (game : Option String) : IO UInt32 := do
  try Sound.withOutput Driver.MacAudio.withSession fun output => do
    let settings ← settings game output.ready
    let start := Shell.startingSize settings.screenHeight
    -- The tour begins at size 1, whatever fits.
    let settings := { settings with screenHeight := 0 }
    let started ← IO.mkRef []
    let seen : IO.Ref (Array Seen) ← IO.mkRef #[]
    let samples ← IO.mkRef 0
    let panels ← IO.mkRef 0
    let dialog := { dialog with look := fun number => do
      let answer ← dialog.look number
      if answer == .open then panels.modify (· + 1)
      return answer }
    let change := fun (f : Seen → Seen) => seen.modify fun all => all.modify (all.size - 1) f
    let watched := appKit.watched fun surface => change fun s =>
      { s with pictures := s.pictures + 1, surfaces := s.surfaces + surface.toNat, surface }
    let kit := { watched with
      openWindow := fun width height title => do
        appKit.openWindow width height title
        let squares ← setPicture
        seen.modify (·.push { width, height, title, squares })
      readback := fun w h budget => do
        let bytes ← appKit.readback w h budget
        change fun s => { s with last := (w, h, bytes) }
        return bytes
      service := fun number rows => do
        appKit.service number rows
        change fun s => { s with menus := s.menus + 1, headings := (rows.map (·.1)).toList } }
    let effect := fun (fx : Main.Fx) => do
      if let .app (.shell (.pcm bytes)) := fx then samples.modify (· + bytes.size / 2)
      Main.carryOut output started dialog fx
    let stats ← Mac.runOnMac kit (touring (if game.isSome then 1 else 0) (Main.program settings)) effect (readBack := true)
    let mut k := 0
    for s in ← seen.get do
      k := k + 1
      let (w, h, bytes) := s.last
      let bytes := if s.surface then PixelFormat.bgra.fromServerRow bytes else bytes
      IO.FS.writeBinFile (System.FilePath.mk folder / s!"window-{k}.ppm")
        (Nes.Frontend.ppm (rgbOf bytes) w.toNat h.toNat)
      IO.println s!"window {k}: {s.width}x{s.height} \"{s.title}\" pictures={s.pictures} surfaces={s.surfaces} \
        last={w}x{h} squares={s.squares} menus={s.menus} {s.headings}"
    IO.println s!"check: usable_height={← usableHeight} starting_size={start} windows={k} pictures={stats.frames} read_back={stats.checked} \
      sound={if output.ready then "ready" else "none"} samples={← samples.get} panel_open={← panels.get} code={stats.code}"
    let heard ← output.status
    IO.println s!"sound: {repr heard.state} accepted={heard.accepted} delivered={heard.delivered} \
      queued={heard.queued} dropped={heard.dropped} underruns={heard.underruns}"
    unless stats.checked == stats.frames do throw (.userError "not every picture was read back")
    -- Now and then none is free and lean-gtk copies the picture; never having one is a fault.
    if stats.surfaces == 0 then throw (.userError "no picture was shown through a surface")
    unless (← seen.get).all (·.squares) do throw (.userError "a picture is enlarged smoothly")
    if (← seen.get).any (·.menus == 0) then throw (.userError "a window had no menu bar")
    if (← panels.get) == 0 then throw (.userError "Open Game did not open the system's panel")
    if output.ready then
      unless heard.accepted == (← samples.get) do throw (.userError "not every sample was taken")
      if heard.accepted > 0 && heard.delivered == 0 then throw (.userError "the sound device took nothing")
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
