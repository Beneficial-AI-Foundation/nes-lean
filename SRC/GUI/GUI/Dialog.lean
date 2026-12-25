import GUI.Files

/-!
# The system's own file dialog (GUI_PLAN.md section 4, row 7)

"Open Game" asks for the file dialog of the system the window is on; the chooser that `GUI.Files` draws in
the window is only for a desktop without one. A dialog is a `Dialog`: one function to open it and one to look
whether the user has finished. Neither waits, as lean-gtk carries out effects between two pictures and the
game goes on behind the dialog.

* On the Mac it is AppKit's open panel (`GUI.MacRun`, `c/gui_mac.m`). LeanNES opens it itself: lean-gtk
  opens its own panel only for a key or a mouse button, not for a choice in the menu bar.
* On other desktops it is a program of the desktop, `zenity` (GNOME and most others) or `kdialog` (KDE),
  as links go to `xdg-open`. It is started without a shell, gets the folder as an argument, and prints
  the path of the chosen file. `desktop` is that `Dialog`.
-/

namespace GUI

/-- A file dialog of the system. Each request has a number, and only the latest one counts. -/
structure Dialog where
  /-- Open the dialog for the request with this number, in this folder. -/
  ask : Nat → String → IO Unit
  /-- What has become of the request with this number. The same question gets the same answer again. -/
  look : Nat → IO Files.Answer
  /-- Take the dialog away, if one is open. -/
  close : IO Unit

namespace Dialog

/-- No dialog: the chooser in the window is used. -/
def none : Dialog := { ask := fun _ _ => pure (), look := fun _ => pure .unavailable, close := pure () }

/-- The title of every dialog. -/
def title : String := "Open a NES Game"

/-- A program and its arguments. -/
abbrev Command := String × Array String

/-- The programs to try, in order: that of the user's desktop first. A folder is given with a "/" at its end,
so that `zenity` opens it and does not select it in the folder above. -/
def commands (kde : Bool) (folder : String) : List Command :=
  let folder := if folder.endsWith "/" then folder else folder ++ "/"
  let zenity : Command := ("zenity", #["--file-selection", "--title=" ++ title, "--filename=" ++ folder,
    "--file-filter=NES games | *.nes *.NES", "--file-filter=All files | *"])
  let kdialog : Command := ("kdialog", #["--title", title, "--getopenfilename", folder,
    "NES games (*.nes *.NES)\nAll files (*)"])
  if kde then [kdialog, zenity] else [zenity, kdialog]

/-- What a program that has ended says. `none` means that there is no such program or that it failed, so
that the next one is tried. Both programs end with 0 after a choice and with 1 after "Cancel". The one line
break at the end is theirs; any other belongs to the name of the file. -/
def answerOf (code : UInt32) (output : String) : Option Files.Answer :=
  let path := if output.endsWith "\n" then (output.dropEnd 1).toString else output
  if code == 1 then some .cancelled
  else if code == 0 && path.startsWith "/" then some (.chosen path)
  else Option.none

/-- A running dialog program. -/
abbrev Child := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }

/-- What `desktop` remembers. -/
inductive Now where
  | idle
  | running (number : Nat) (child : Child) (rest : List Command)
  | ended (number : Nat) (answer : Files.Answer)

/-- Start the first of these programs that can be started. -/
private def start (number : Nat) : List Command → IO Now
  | [] => return .ended number .unavailable
  | (cmd, args) :: rest => do
    try
      -- A session of its own, so that `kill` also reaches what the program has started.
      let child ← IO.Process.spawn {
        cmd, args, setsid := true, stdin := .null, stdout := .piped, stderr := .null }
      return .running number child rest
    catch _ => start number rest

/-- End a program and what it has started. `kill` is for its session, which the program itself makes just after
it was started; until then there is nothing to kill, so this tries again, for half a second at most. -/
private def stop (child : Child) (tries : Nat := 100) : IO Unit := do
  for _ in [0:tries] do
    try child.kill catch _ => pure ()
    let ended ← try pure (← child.tryWait).isSome catch _ => pure true
    if ended then return
    IO.sleep 5

/-- The dialog of the desktop, by one of the programs that `commands` lists for a folder. -/
def desktop (commands : String → List Command) : IO Dialog := do
  let now ← IO.mkRef Now.idle
  let close := do
    if let .running _ child _ ← now.swap .idle then
      stop child
  return {
    close
    ask := fun number folder => do
      close
      now.set (← start number (commands folder))
    look := fun number => do
      match ← now.get with
      | .ended n answer => return if n == number then answer else .cancelled
      | .idle => return .cancelled
      | .running n child rest =>
        if n != number then return .cancelled
        let some code ← child.tryWait | return .open
        -- What it printed, a path, fits in the pipe, so the program never waits for this.
        let output ← try child.stdout.readToEnd catch _ => pure ""
        match answerOf code output with
        | some answer => now.set (.ended number answer); return answer
        | Option.none => now.set (← start number rest); return .open }

/-- Whether the user's desktop is KDE, as `XDG_CURRENT_DESKTOP` says: names with ":" between them. -/
def isKde (names : String) : Bool := (names.splitOn ":").contains "KDE"

end Dialog

end GUI
