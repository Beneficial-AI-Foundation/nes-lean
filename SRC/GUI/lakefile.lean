import Lake

open System Lake DSL

/-!
# The LeanNES window on lean-gtk (GUI_PLAN.md, design D-a)

A second Lake package beside the emulator. It requires the emulator (`SRC/LEAN`, package
`nes`) and lean-gtk (`deps/lean-gtk`, put there by `SRC/scripts/fetch-lean-gtk.sh`) by path.
`SRC/LEAN` itself keeps no Lake dependency.

## Layout

* `GUI.lean`, `GUI/`  the window's code, modules `GUI.*`.
* `GUITest/`  the tests, modules `GUITest.*`; `GUITest/Registry.lean` lists them.
* `apps/`  the executables' root modules: a `main` and nothing else.
* `c/`  C files of this package: `gui_audio.c`, the C side of `GUI.Audio`.
* `scripts/`  checks that need a real X server; they start a private one (`x11-hello.sh`).

Both libraries are found by globs, so a new `GUI.*` or `GUITest.*` module needs no line here; a
new executable or C object does. A module is never both a library module and an executable
root: a module that defines `main` gets a C `main`, and two of those in one program do not link.
The roots in `apps/` are the only modules outside the `GUI.` and `GUITest.` prefixes; nothing
imports them. Module names are global across the three packages: lean-gtk owns `LeanGtk.` and
`Tests.`, the emulator `CODE.`, `SPEC.`, `PROOF.` and `Test.`.

## Sound

`GUI.Audio` calls C: the sound output `SRC/NATIVE/audio.c` (compiled from its place; the Tcl/Tk
app links the same file) through `c/gui_audio.c`. The two objects are `moreLinkObjs` of the
library `GUI`, so Lake links them into every executable that imports a module of `GUI`, of this
package or of another. What the linker needs besides the objects is `moreLinkArgs` of the
package, because Lake gives an executable its own package's arguments and not those of the
libraries it imports: a later executable of this package needs no line for sound.
-/

package gui where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
  -- What the two sound objects need from the system when a program is linked.
  -- macOS: Core Audio's queues are in the framework AudioToolbox.
  -- Linux: nothing more. `audio.c` uses `dlopen` (it looks for ALSA when the program runs) and
  -- `c/gui_audio.c` a POSIX lock, and Lake's link line for a Lean program ends with `-ldl -pthread`.
  moreLinkArgs := if System.Platform.isOSX then #["-framework", "AudioToolbox"] else #[]

require nes from "../LEAN"
require «lean-gtk» from "../../deps/lean-gtk"

/-- `SRC/NATIVE`: the C files this package shares with the Tcl/Tk app. -/
def nativeDir (pkg : Package) : FilePath := pkg.dir / ".." / "NATIVE"

/-- The compiler's arguments for the C files of the sound output. They are part of the objects'
trace: a change here compiles both again. -/
def soundFlags : Array String := #["-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra"]

/-- The job of a C source file that also carries the traces of the `headers` it includes, so
that a change to any of the files compiles the object again. (`Job.add` would not do: it drops
the trace of the job it adds.) -/
def sourceWithHeaders (source : FilePath) (headers : Array FilePath) : SpawnM (Job FilePath) := do
  let mut job ← inputTextFile source
  for header in headers do
    job := job.zipWith (fun file _ => file) (← inputTextFile header)
  return job

/-- The sound output, `SRC/NATIVE/audio.c`: plain C, compiled where it is, with no include
path. Compiled again when `audio.c` or `audio.h` changes. -/
target audioDevice pkg : FilePath := do
  let dir := nativeDir pkg
  let src ← sourceWithHeaders (dir / "audio.c") #[dir / "audio.h"]
  buildO (pkg.buildDir / "c" / "audio.o") src #[] soundFlags "cc"

/-- The C side of `GUI.Audio`, `c/gui_audio.c`: the functions of `audio.h` behind the calling
convention of compiled Lean. Compiled again when it, `audio.h` or the Lean toolchain changes. -/
target audioGlue pkg : FilePath := do
  let dir := nativeDir pkg
  let src ← sourceWithHeaders (pkg.dir / "c" / "gui_audio.c") #[dir / "audio.h"]
  buildO (pkg.buildDir / "c" / "gui_audio.o") src
    #["-I", (← getLeanIncludeDir).toString, "-I", dir.toString] soundFlags "cc" getLeanTrace

/-- The window: `GUI.lean` and every module under `GUI/`. An executable that imports one of
them is linked with the two objects of the sound output. -/
@[default_target]
lean_lib GUI where
  globs := #[.andSubmodules `GUI]
  moreLinkObjs := #[audioDevice, audioGlue]

/-- The tests and their registry: every module under `GUITest/`. -/
@[default_target]
lean_lib GUITest where
  globs := #[.submodules `GUITest]

/-- One window with the fixed 256×240 test picture of `GUI.Hello`. Needs no emulator. -/
@[default_target]
lean_exe «leannes-hello» where
  srcDir := "apps"
  root := `LeannesHello

/-- LeanNES, the window on lean-gtk, with `--help`, `--version` and `--selftest`. -/
@[default_target]
lean_exe leannes where
  srcDir := "apps"
  root := `Leannes

/-- The test runner (`lake exe gui-tests`, `lake test`): every test of `GUITest.registry`.
Needs no display. -/
@[default_target, test_driver]
lean_exe «gui-tests» where
  srcDir := "apps"
  root := `GuiTests
