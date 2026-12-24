import GUI.Dialog
import GUITest.Kit

/-!
# Tests of `GUI.Dialog`: the desktop's file dialog

The programs here are `sh` with a small script in the place of `zenity` and `kdialog`: no dialog is shown.
-/

namespace GUITest.Dialog

open GUI

/-- The desktop's own program comes first, and the folder ends with one "/". -/
def commands : Case where
  name := "dialog.commands"
  run := do
    let names := fun (kde : Bool) => (GUI.Dialog.commands kde "/games").map (·.1)
    check "the order" (names false == ["zenity", "kdialog"] && names true == ["kdialog", "zenity"])
    for folder in ["/games/a b", "/games/a b/"] do
      for (name, args) in GUI.Dialog.commands false folder do
        check s!"the folder for {name}, found {args}"
          (args.contains (if name == "zenity" then "--filename=/games/a b/" else "/games/a b/"))
    check "KDE" (Dialog.isKde "KDE" && Dialog.isKde "X:KDE" && !Dialog.isKde "ubuntu:GNOME" && !Dialog.isKde "")

/-- What a program that has ended says. -/
def answers : Case where
  name := "dialog.answers"
  run := do
    let of := Dialog.answerOf
    check "a file" (of 0 "/a b/c.nes\n" == some (.chosen "/a b/c.nes"))
    check "a line break in its name" (of 0 "/a\nb\n\n" == some (.chosen "/a\nb\n"))
    check "Cancel" (of 1 "" == some .cancelled)
    check "a failure" (of 255 "" == none && of 0 "" == none && of 0 "a.nes\n" == none)
    check "folders" (Files.folderOf "/a b/c.nes" == "/a b" && Files.folderOf "/c.nes" == "/")

/-- Look until the dialog has ended, for at most five seconds. -/
private partial def ended (dialog : GUI.Dialog) (number : Nat) (left : Nat := 500) : IO Files.Answer := do
  let answer ← dialog.look number
  if answer != .open || left == 0 then return answer
  IO.sleep 10
  ended dialog number (left - 1)

/-- Real programs: a choice, Cancel, one that fails or is missing before another, none at all, an answer to
an old request, and a dialog that is taken away. -/
def programs : Case where
  name := "dialog.programs"
  run := do
    let sh := fun (script : String) => (("sh", #["-c", script]) : Dialog.Command)
    let missing : Dialog.Command := ("leannes-no-such-program", #[])
    let result := fun (list : List Dialog.Command) => do
      let dialog ← Dialog.desktop fun _ => list
      dialog.ask 3 "/"
      let answer ← ended dialog 3
      check "the same answer again" ((← dialog.look 3) == answer)
      return answer
    check "a choice" ((← result [sh "echo '/a b.nes'", sh "echo /other"]) == .chosen "/a b.nes")
    check "Cancel" ((← result [sh "exit 1", sh "echo /other"]) == .cancelled)
    check "the next program" ((← result [missing, sh "exit 255", sh "echo /c.nes"]) == .chosen "/c.nes")
    check "no program" ((← result [missing]) == .unavailable && (← result []) == .unavailable)
    IO.FS.withTempDir fun dir => do
      let mark := dir / "mark"
      let dialog ← Dialog.desktop fun _ => [sh s!"sleep 0.6; echo x > '{mark}'"]
      dialog.ask 1 "/"
      check "it is open" ((← dialog.look 1) == .open)
      check "an old request" ((← dialog.look 0) == .cancelled)
      dialog.close
      check "it is gone" ((← dialog.look 1) == .cancelled)
      IO.sleep 900
      check "its program was ended" (!(← mark.pathExists))

end GUITest.Dialog
