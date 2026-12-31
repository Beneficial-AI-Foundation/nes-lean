import GUI.Main

/-!
# What `--check-window` does on macOS (`GUI.MacRun`) and on Windows (`GUI.Win`)
-/

namespace GUI.Check

open LeanGtk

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

end GUI.Check
