import GUI.Win
import GUITest.Main

/-!
# Tests of `GUI.Win`: a window for each size, and the dialog of Windows

`GUI.Win` runs here with lean-gtk's Win32 loop on a made-up desktop. No Windows is needed, and none of this
shows what the real one does: for that there is `leannes --check-window`.
-/

namespace GUITest.Win

open LeanGtk GUI

/-- An input record of lean-gtk's `docs/windows.md`: 136 bytes, given by its numbers and their places. -/
def record (fields : List (Nat × UInt32)) : ByteArray := Id.run do
  let mut bytes : ByteArray := ⟨.replicate 136 0⟩
  for (place, n) in fields do
    for k in [0:4] do bytes := bytes.set! (place + k) (n >>> (8 * k).toUInt32).toUInt8
  return bytes

/-- UTF-16, the low byte first. -/
def utf16 (text : String) : ByteArray :=
  text.toList.foldl (init := .empty) fun out c =>
    let unit := fun (out : ByteArray) (n : Nat) => (out.push n.toUInt8).push (n / 256).toUInt8
    if c.toNat < 0x10000 then unit out c.toNat
    else unit (unit out (0xD800 + (c.toNat - 0x10000) / 1024)) (0xDC00 + (c.toNat - 0x10000) % 1024)

/-- The made-up desktop. -/
structure Desk where
  now : Nat := 0
  records : List ByteArray := []
  /-- The windows so far: width and height. -/
  windows : Array (Nat × Nat) := #[]
  opened : Bool := false
  /-- The titles that windows were given. -/
  titles : Array String := #[]
  pixels : ByteArray := .empty
  /-- Pictures shown in all windows. -/
  pictures : Nat := 0
  /-- The number and the filter of each dialog. -/
  dialogs : Array (UInt32 × String) := #[]
  choice : Option ByteArray := none

/-- lean-gtk's operations on this desktop. As on Windows, no record says that a new window is shown. `user` is called before each wait. -/
def native {σ μ ε ρ : Type} (desk : IO.Ref Desk) (user : IO Unit) : Win.Native σ μ ε ρ := fun effect => {
  now := return (← desk.get).now
  openWindow := fun w h _ => desk.modify fun d => { d with
    windows := d.windows.push (w.toNat, h.toNat), opened := true
    records := [record [(0, 1), (16, w), (20, h), (32, 96)], record [(0, 2)]] }
  configure := fun s => desk.modify fun d => { d with titles := d.titles.push s.title }
  closeWindow := desk.modify fun d => { d with opened := false, records := [] }
  next := fun ns => do
    user
    let d ← desk.get
    match d.records with
    | r :: rest => desk.set { d with records := rest }; return some r
    | [] =>
      -- A wait without an end lasts a second here, so that `user` can act.
      desk.set { d with now := d.now + min ns.toNat 1000000000 }
      return none
  present := fun w h row rows => desk.modify fun d =>
    let size := 4 * w.toNat * h.toNat
    let old := if d.pixels.size == size then d.pixels else ⟨.replicate size 0⟩
    { d with
      now := d.now + 1000000, pictures := d.pictures + 1
      pixels := rows.copySlice 0 old (4 * w.toNat * row.toNat) rows.size }
  readback := fun _ _ => return (← desk.get).pixels
  copy := fun _ _ => return false
  paste := fun _ => return none
  files := fun _ => return none
  dialog := fun serial d _ => desk.modify fun s =>
    { s with dialogs := s.dialogs.push (serial, LeanGtk.Win.Dialog.pattern d) }
  chosen := desk.modifyGet fun d => (d.choice, { d with choice := none })
  appearance := throw (.userError "the app does not follow the settings")
  ime := fun _ => return
  publish := fun _ _ => return
  request := return none
  jobs := Driver.jobOps effect }

/-- `--check-window` itself: a window for each size, each picture read back, and the dialog. -/
def tour : Case where
  name := "win.tour"
  run := IO.FS.withTempDir fun dir => do
    let desk ← IO.mkRef {}
    let out ← IO.mkRef {}
    let code ← IO.withStdout (.ofBuffer out) (Win.checkWindow (native desk (pure ())) dir.toString none)
    let said := (String.fromUTF8? (← out.get).data).getD ""
    check s!"the check passes: {said}" (code == 0)
    let d ← desk.get
    let bar := Menus.barHeight .win
    check s!"a window for each size, found {d.windows}"
      (d.windows == #[1, 2, 3, 4].map fun n => (256 * n, 240 * n + bar))
    check "the last window is closed" (!d.opened)
    check s!"one dialog for .nes files, found {d.dialogs}" (d.dialogs.map (·.2) == #["*.nes"])

/-- A game that does nothing. -/
private def blankGame : ByteArray :=
  ByteArray.mk #[0x4E, 0x45, 0x53, 0x1A, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ++ ByteArray.mk (Array.replicate (16384 + 8192) 0)

/-- Ctrl+O opens the dialog; the file that is chosen, also on another computer, is the one that is read, and
its name is the title of the same window. A dialog that fails brings the chooser in the window. -/
def dialog : Case where
  name := "win.dialog"
  run := do
    for (outcome, chosen) in [((1 : UInt32), "\\\\server\\games\\spiel – 日本😀.nes"), (1, "C:\\a b.nes"), (2, ""), (3, "")] do
      let desk ← IO.mkRef {}
      let step ← IO.mkRef 0
      let read ← IO.mkRef []
      let listed ← IO.mkRef 0
      let user := do
        let d ← desk.get
        if d.records.isEmpty && d.pictures > 0 then
          match ← step.get with
          | 0 =>
            -- Left Control and O.
            let key := [(4, 0x18), (8, 4), (40, 0x4F)]
            desk.set { d with records := [record ((0, 14) :: key), record ((0, 15) :: key)] }
            step.set 1
          | 1 =>
            if let some (serial, _) := d.dialogs[0]? then
              desk.set { d with choice := some (utf16 chosen), records := [record [(0, 17), (4, serial), (16, outcome)]] }
              step.set 2
          | n =>
            step.set (n + 1)
            if n == 200 then desk.set { d with records := [record [(0, 4)]] }
        else if d.now > 60000000000 then throw (.userError "the app does not end")
      let effect := fun (dialog : Dialog) (fx : GUI.Main.Fx) => do
        match fx with
        | .app (.files (.read grant)) =>
          read.modify (grant.source.path :: ·)
          return some (.read grant (.ok blankGame))
        | .app (.files (.list ticket)) => listed.modify (· + 1); return some (.listed ticket none)
        | fx => GUI.Main.carryOut Sound.silent (← IO.mkRef []) dialog fx
      let settings : App.Settings := { backend := .win, version := "test", systemDialog := true, folder := "C:/x" }
      discard <| Win.runApp (native desk user) (GUI.Main.program settings) effect
      let d ← desk.get
      check s!"one dialog, found {d.dialogs.size}" (d.dialogs.size == 1)
      let path := chosen.map fun c => if c == '\\' then '/' else c
      check s!"the files read are {← read.get}" ((← read.get) == if outcome == 1 then [path] else [])
      check "the chooser is for a dialog that failed" ((← listed.get) == if outcome == 3 then 1 else 0)
      if outcome == 1 then
        check s!"the title, found {d.titles}" (d.titles.back? == some (Files.title path))
      -- The chooser has no room at size 1: it is in a second window, which must get the list of the folder.
      check s!"the windows, found {d.windows}" (d.windows.size == if outcome == 3 then 2 else 1)

end GUITest.Win
