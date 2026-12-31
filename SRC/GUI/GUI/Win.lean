import GUI.Check
import GUI.Measure
import LeanGtk.Driver.Win

/-!
# LeanNES in a window of Windows (GUI_PLAN.md, phase W6)

`GUI.Main.program` on lean-gtk's Win32 loop. The menu bar is the one that `GUI.Menus` draws, as on X11. lean-gtk
declares its functions for Windows on every system and lets them refuse elsewhere, so this module can be part
of every program, and the tests run `runWindows` with made-up operations.

## A window for each size

lean-gtk does not resize an open window. So `runWindows` does what `Main.runMac` does for a new key: it ends
the loop, which closes the window, and starts another one with the same model (`Main.inOneWindow`). The title
is not in the key: lean-gtk gives an open window a new title.

A point is as many pixels as the user's display settings say: at 150 % size 2 is 768 pixels wide.

## The file dialog

`Panel` opens the dialog of Windows through lean-gtk's own function. lean-gtk's command for it is not used, as
on the Mac: it opens a dialog only for a recent key or mouse button and only grants files on a drive with a
letter, not those of another computer. The end of a dialog is an input record, which `Panel.around` takes out of the
records before lean-gtk's loop sees it. Windows opens the dialog in the folder where it was last.

## `--check-window <folder> [<game.nes>]`

A check for developers, as on the Mac: it opens the app at each of the sizes 1 to 4, then the file dialog, and
quits. Every picture is read back from the window and compared with what was drawn. The last picture of window `k`
is written to `<folder>/window-<k>.ppm`.
-/

namespace GUI.Win

open LeanGtk

/-! ## The file dialog -/

/-- The latest request for a dialog, and what has become of it. -/
abbrev Panel := IO.Ref (Option (Nat × Files.Answer))

/-- What the dialog is asked for. The user can still choose to type any other name. -/
def request : DialogRequest :=
  { id := 0, mode := .openFile, title := Dialog.title, types := ["nes"] }

/-- The number of a request for lean-gtk, where it is never 0. -/
def serial (number : Nat) : UInt32 := (number % 0xffffffff + 1).toUInt32

/-- The path in the dialog's answer, with "/" between its parts; `none` if it is not text. -/
def pathOf (units : ByteArray) : Option String :=
  let text := LeanGtk.Win.Clipboard.units units
  if text.dropped != 0 || text.high.isSome || text.text.isEmpty then none
  else some (LeanGtk.Win.Drop.slashes text.text)

section
variable {μ ε ρ τ : Type}

/-- The dialog of Windows, opened with these operations. -/
def Panel.dialog (panel : Panel) (ops : LeanGtk.Win.Loop.Ops IO μ ε ρ τ) : Dialog where
  ask number _ := do
    panel.set (some (number, .open))
    try ops.dialog (serial number) request 0xffffffffffffffff
    catch _ => panel.set (some (number, .unavailable))
  look number := do
    match ← panel.get with
    | some (n, answer) => return if n == number then answer else .cancelled
    | none => return .cancelled
  -- lean-gtk closes it with the window.
  close := pure ()

/-- Whether a record is about a dialog. If it ends the latest one, its answer is kept. -/
def Panel.hear (panel : Panel) (ops : LeanGtk.Win.Loop.Ops IO μ ε ρ τ) (record : ByteArray) : IO Bool := do
  let .ok (some (number, outcome)) := LeanGtk.Win.Dialog.notice? record | return false
  if let some (latest, .open) ← panel.get then
    if serial latest == number then
      let answer : Files.Answer ← match outcome with
        | .chosen => do
          match (← ops.chosen).bind pathOf with
          | some path => pure (.chosen path)
          | none => pure .unavailable
        | .cancelled => pure .cancelled
        | .failed => pure .unavailable
      panel.set (some (latest, answer))
  return true

/-- The operations without the records about dialogs. A dialog ends with its window. -/
def Panel.around (panel : Panel) (ops : LeanGtk.Win.Loop.Ops IO μ ε ρ τ) :
    LeanGtk.Win.Loop.Ops IO μ ε ρ τ :=
  { ops with
    next := fun time => do
      let some record ← ops.next time | return none
      -- `none` is what the loop gets when a wait is over.
      return if ← panel.hear ops record then none else some record
    closeWindow := do
      ops.closeWindow
      panel.modify (·.map fun (n, answer) => (n, if answer == .open then .cancelled else answer)) }

end

/-! ## Running it -/

/-- lean-gtk's operations for a program with these effects. -/
abbrev Native (σ μ ε ρ : Type) :=
  (Main.Step σ ε → IO (Option ρ)) → LeanGtk.Win.Loop.Ops IO μ (Main.Step σ ε) ρ (_root_.Task μ)

/-- The record that says that the window is on the screen, tag 5. -/
def shownRecord : ByteArray := ⟨#[5] ++ .replicate 135 0⟩

/-- The operations, with `shownRecord` after the first record of each window, which tells its size. lean-gtk
sends one only for a window that was hidden before, but `Main.update` waits for it in every new window. -/
def announced {μ ε ρ τ : Type} (fresh due : IO.Ref Bool) (ops : LeanGtk.Win.Loop.Ops IO μ ε ρ τ) :
    LeanGtk.Win.Loop.Ops IO μ ε ρ τ :=
  { ops with
    openWindow := fun w h title => do
      ops.openWindow w h title
      fresh.set true
      due.set false
    next := fun time => do
      if ← due.swap false then return some shownRecord
      let record ← ops.next time
      if let some bytes := record then
        if bytes.extract 0 4 == ⟨#[1, 0, 0, 0]⟩ && (← fresh.swap false) then due.set true
      return record }

/-- Run a program until it quits, in a new window whenever `key` of its model changes. `moved` is applied to
the model for each new window, where lean-gtk's clock begins again. With `readBack` every picture is read
back from the window and compared; a difference is an error. The result adds up all windows. -/
def runWindows {σ μ ε ρ : Type} (native : Native σ μ ε ρ) (p : Program σ μ ε ρ)
    (key : σ → WindowKey) (moved : σ → σ) (host : Host.Config μ .default) (effect : ε → IO (Option ρ))
    (readBack : Bool := false) : IO LeanGtk.Win.Loop.Stats := do
  let left : IO.Ref (Option σ) ← IO.mkRef none
  let ops := announced (← IO.mkRef false) (← IO.mkRef false) <| native fun
    | .inner fx => effect fx
    | .sharp _ => return none
    | .leave model => do left.set (some model); return none
  let cfg : LeanGtk.Win.Loop.Config μ .default := {
    backend := {
      fonts := ← Driver.startupFonts none, background := .ofRgb 0 0 0, host
      applicationName := "LeanNES" }
    checkFrames := readBack }
  let mut start := p.init
  let mut total : LeanGtk.Win.Loop.Stats := {}
  repeat
    let first ← Driver.checked
      (LeanGtk.Win.Loop.start (Main.inOneWindow p key (fun _ => false) start) cfg .ordinary)
    let stats ← Driver.drive first (fun s => do Driver.checked (← LeanGtk.Win.Loop.perform ops s))
      (LeanGtk.Win.Loop.cleanup ops)
    total := { total with
      frames := total.frames + stats.frames, checked := total.checked + stats.checked
      code := stats.code, refused := total.refused + stats.refused, refusal := total.refusal <|> stats.refusal }
    match ← left.swap none with
    | none => break
    | some model => start := (moved model, [])
  return total

/-- Run `p`, which is `Main.program`, with a dialog of its own. `effect` gets that dialog. -/
def runApp (native : Native Main.Model App.Msg Main.Fx Files.Reply)
    (p : Program Main.Model App.Msg Main.Fx Files.Reply)
    (effect : Dialog → Main.Fx → IO (Option Files.Reply)) (readBack : Bool := false) :
    IO LeanGtk.Win.Loop.Stats := do
  let panel : Panel ← IO.mkRef none
  runWindows (fun fx => panel.around (native fx)) p (Main.windowKey ·.app) Main.restartClock App.host
    (effect (panel.dialog (native fun _ => return none))) readBack

/-- The height of the screen for `App.Settings.screenHeight`, when the inside of a window can be `usable`
points high. `Shell.startingSize` leaves 140 for the bars, of which only our menu bar is not taken off here. -/
def screenHeight (usable : Nat) : Nat := usable - Menus.barHeight .win + 140

/-- How high the inside of a window can be; without an answer, so little that the window starts at size 1. -/
def usableHeight : IO Nat := do
  try return (← Driver.Win.room).h.toRat.floor.toNat catch _ => return 0

/-- What the app is started with. -/
def settings (game : Option String) (soundDevice : Bool) : IO App.Settings :=
  return { backend := .win, version := Main.version, game, soundDevice, systemDialog := true
           screenHeight := screenHeight (← usableHeight)
           folder := LeanGtk.Win.Drop.slashes (← IO.currentDir).toString }

/-- Open the window and run it until it is closed. -/
def runWindow (game : Option String) : IO UInt32 := do
  try
    Sound.withOutput Driver.Audio.withSession fun output => do
      let started ← IO.mkRef []
      return (← runApp (Driver.Win.operations ·) (Main.program (← settings game output.ready))
        (Main.carryOut output started)).code
  catch e => Main.fail (toString e)

/-! ## `--measure` and `--check-window` -/

/-- `Measure.measureApp` in a window of Windows. -/
def measureApp (game : String) (size seconds : Nat) : IO Measure.Summary := do
  discard <| Measure.load game
  let watch ← IO.mkRef {}
  let started ← IO.mkRef []
  -- The times of the first and the latest picture.
  let shown : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
  let seen := fun (_ : Instant) => do
    let time ← IO.monoNanosNow
    shown.modify fun times => some ((times.elim time (·.1)), time)
  let p := Measure.sized (Main.program (← settings (some game) false)) size
  let stats ← runWindows (Driver.Win.operations · seen) (Measure.program p (·.app))
    (Main.windowKey ·.main.app) (fun ⟨main, tally⟩ => ⟨Main.restartClock main, tally⟩) App.host
    (Measure.perform (Main.carryOut Sound.silent started .none) watch (seconds * 1000000000))
  let watch ← watch.get
  if watch.elapsed == 0 then throw (.userError "the window was closed before two frames were run")
  let (first, last) := (← shown.get).getD (0, 0)
  return Measure.summary size watch stats.frames (last - first)

/-- One window of the check. -/
structure Seen where
  width : UInt32
  height : UInt32
  /-- The last picture as it was read back: its size, and its pixels in the order blue, green, red, alpha. -/
  last : UInt32 × UInt32 × ByteArray := (0, 0, .empty)

/-- Run the check with these operations. The exit code is 1 when something fails. -/
def checkWindow (native : Native Main.Model App.Msg Main.Fx Files.Reply) (folder : String)
    (game : Option String) : IO UInt32 := do
  try Sound.withOutput Driver.Audio.withSession fun output => do
    let settings ← settings game output.ready
    let start := Shell.startingSize settings.screenHeight
    -- The tour begins at size 1, whatever fits.
    let settings := { settings with screenHeight := 0 }
    let started ← IO.mkRef []
    let seen : IO.Ref (Array Seen) ← IO.mkRef #[]
    let samples ← IO.mkRef 0
    let panels ← IO.mkRef 0
    let watched : Native Main.Model App.Msg Main.Fx Files.Reply := fun fx =>
      let ops := native fx
      { ops with
        openWindow := fun width height title => do
          ops.openWindow width height title
          seen.modify (·.push { width, height })
        readback := fun w h => do
          let bytes ← ops.readback w h
          seen.modify fun all => all.modify (all.size - 1) fun s => { s with last := (w, h, bytes) }
          return bytes }
    let effect := fun (dialog : Dialog) (fx : Main.Fx) => do
      if let .app (.shell (.pcm bytes)) := fx then samples.modify (· + bytes.size / 2)
      let reply ← Main.carryOut output started dialog fx
      if let some (.asked _ .open) := reply then panels.modify (· + 1)
      return reply
    let p := Check.touring (if game.isSome then 1 else 0) (Main.program settings)
    let stats ← runApp watched p effect (readBack := true)
    let mut k := 0
    for s in ← seen.get do
      k := k + 1
      let (w, h, bytes) := s.last
      IO.FS.writeBinFile (System.FilePath.mk folder / s!"window-{k}.ppm")
        (Nes.Frontend.ppm (Check.rgbOf (PixelFormat.bgra.fromServerRow bytes)) w.toNat h.toNat)
      IO.println s!"window {k}: {s.width}x{s.height} last={w}x{h}"
    let heard ← output.status
    IO.println s!"check: usable_height={← usableHeight} starting_size={start} windows={k} \
      pictures={stats.frames} read_back={stats.checked} refused={stats.refused} \
      sound={if output.ready then "ready" else "none"} samples={← samples.get} \
      accepted={heard.accepted} delivered={heard.delivered} panel_open={← panels.get} code={stats.code}"
    unless k == Shell.sizes.length do throw (.userError "not every size had a window")
    unless stats.frames > 0 && stats.checked == stats.frames do
      throw (.userError "not every picture was read back")
    if (← panels.get) == 0 then throw (.userError "Open Game did not open the system's dialog")
    if output.ready then
      unless heard.accepted == (← samples.get) do throw (.userError "not every sample was taken")
      if heard.accepted > 0 && heard.delivered == 0 then throw (.userError "the sound device took nothing")
    return stats.code
  catch e => Main.fail s!"check-window: {e}"

/-- LeanNES on Windows. Returns the exit code, as `GUI.Main.main`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-window", folder] => checkWindow (Driver.Win.operations ·) folder none
  | ["--check-window", folder, game] => checkWindow (Driver.Win.operations ·) folder (some game)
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

end GUI.Win
