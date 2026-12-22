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
* `c/`  C files of this package: `gui_audio.c`, the C side of `GUI.Audio`, and `gui_mac.m`, what
  `GUI.MacRun` needs from macOS (only for `leannes-mac`).
* `scripts/`  checks that need a real X server; they start a private one (`x11-hello.sh`).
* `macos-build.sh`  builds the native Mac program, `leannes-mac` below.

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

## macOS

The linker that comes with Lean (`ld64.lld`) cannot link Apple's frameworks: it does not look into
Apple's SDK, and the libraries of the SDK are listed there for `arm64e` only, which Apple's own
linker accepts for an `arm64` program and `ld64.lld` does not. So `appleArgs` names the SDK and
Apple's linker; both come with the Command Line Tools. The paths are found when Lake reads this file
and are then kept: after installing or moving the tools run `lake -R build` once.

`leannes`, `leannes-hello` and `gui-tests` are X11 programs on macOS too. The native program is
`leannes-mac`, which exists only there.
-/

/-- The answer of `xcrun` to these arguments, a path; nothing if this is not a Mac or there is no
such path. -/
def xcrun (args : Array String) : IO String := do
  if !System.Platform.isOSX then return ""
  try
    let out ← IO.Process.output { cmd := "xcrun", args }
    let path := out.stdout.trimAscii.toString
    return if out.exitCode == 0 && (← FilePath.pathExists path) then path else ""
  catch _ => return ""

/-- The folder of Apple's SDK. -/
def sdk : String := run_io xcrun #["--sdk", "macosx", "--show-sdk-path"]

/-- Apple's linker. -/
def appleLinker : String := run_io xcrun #["--find", "ld"]

/-- The oldest macOS that the C files are compiled for and the programs are linked for. -/
def macosTarget : String := "-mmacosx-version-min=14.0"

/-- What every program needs to be linked with Apple's frameworks. `-w` turns the linker's warnings
off, not its errors: it warns of each of the hundreds of objects that Lean compiles for the macOS it
runs on, and of those of Lean's own libraries (for macOS 15). -/
def appleArgs : Array String :=
  #["--ld-path=" ++ appleLinker, "--sysroot=" ++ sdk,
    "-F" ++ sdk ++ "/System/Library/Frameworks", "-L" ++ sdk ++ "/usr/lib", macosTarget, "-Wl,-w"]

package gui where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
  -- What the two sound objects need from the system when a program is linked.
  -- macOS: Core Audio's queues are in the framework AudioToolbox.
  -- Linux: nothing more. `audio.c` uses `dlopen` (it looks for ALSA when the program runs) and
  -- `c/gui_audio.c` a POSIX lock, and Lake's link line for a Lean program ends with `-ldl -pthread`.
  moreLinkArgs := if System.Platform.isOSX then appleArgs ++ #["-framework", "AudioToolbox"] else #[]

require nes from "../LEAN"
require «lean-gtk» from "../../deps/lean-gtk"

/-- `SRC/NATIVE`: the C files this package shares with the Tcl/Tk app. -/
def nativeDir (pkg : Package) : FilePath := pkg.dir / ".." / "NATIVE"

/-- The compiler's arguments for the C files of the sound output. They are part of the objects'
trace: a change here compiles both again. -/
def soundFlags : Array String :=
  #["-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra"] ++
    if System.Platform.isOSX then #[macosTarget] else #[]

/-- The job of a C source file that also carries the traces of the `headers` it includes, so
that a change to any of the files compiles the object again. (`Job.add` would not do: it drops
the trace of the job it adds.) -/
def sourceWithHeaders (source : FilePath) (headers : Array FilePath) : SpawnM (Job FilePath) := do
  let mut job ← inputTextFile source
  for header in headers do
    job := job.zipWith (fun file _ => file) (← inputTextFile header)
  return job

/-- Where a C file finds `lean.h`. Its assertions put the header's path into the program: they get `lean/`
instead of the toolchain's folder, which is in the home folder of whoever builds. -/
def leanHeaders (option : String) : FetchM (Array String) := do
  let headers := (← getLeanIncludeDir).toString
  return #[option, headers, s!"-ffile-prefix-map={headers}=lean"]

/-- The sound output, `SRC/NATIVE/audio.c`: plain C, compiled where it is, with no include
path. Compiled again when `audio.c` or `audio.h` changes. -/
target audioDevice pkg : FilePath := do
  -- Every program needs this object, so this is the message that a Mac without an SDK gets.
  if System.Platform.isOSX && (sdk.isEmpty || appleLinker.isEmpty) then
    error "no macOS SDK or no Apple linker found: run `xcode-select --install`, then `lake -R build`"
  let dir := nativeDir pkg
  let src ← sourceWithHeaders (dir / "audio.c") #[dir / "audio.h"]
  buildO (pkg.buildDir / "c" / "audio.o") src #[] soundFlags "cc"

/-- The C side of `GUI.Audio`, `c/gui_audio.c`: the functions of `audio.h` behind the calling
convention of compiled Lean. Compiled again when it, `audio.h` or the Lean toolchain changes. -/
target audioGlue pkg : FilePath := do
  let dir := nativeDir pkg
  let src ← sourceWithHeaders (pkg.dir / "c" / "gui_audio.c") #[dir / "audio.h"]
  buildO (pkg.buildDir / "c" / "gui_audio.o") src
    ((← leanHeaders "-I") ++ #["-I", dir.toString]) soundFlags "cc" getLeanTrace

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

meta if System.Platform.isOSX then do

/-- lean-gtk's folder with the C files of its AppKit backend. -/
def appKitDir (pkg : Package) : FilePath := pkg.dir / ".." / ".." / "deps" / "lean-gtk" / "c" / "macos"

/-- lean-gtk's AppKit side, compiled as its `scripts/macos-build.sh` does. It has the `main` of the
program, which starts `lgtk_appkit_client_main` on a thread of its own. -/
target appKit pkg : FilePath := do
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_appkit.m") #[dir / "lgtk_appkit.h", dir / "lgtk_ax.inc"]
  buildO (pkg.buildDir / "c" / "lgtk_appkit.o") src #["-I", dir.toString, "-isysroot", sdk]
    #["-std=c11", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-fobjc-arc", "-fblocks", macosTarget] "cc"

/-- The functions that `GUI.MacRun` declares, compiled as lean-gtk's `scripts/macos-lean.sh` does. -/
target appKitBridge pkg : FilePath := do
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_appkit_lean.c") #[dir / "lgtk_appkit.h"]
  buildO (pkg.buildDir / "c" / "lgtk_appkit_lean.o") src
    ((← leanHeaders "-isystem") ++ #["-I", dir.toString])
    #["-std=c11", "-Wall", "-Wextra", macosTarget] "cc" getLeanTrace

/-- The functions of our own that `GUI.MacRun` declares, `c/gui_mac.m`. -/
target macGlue pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "gui_mac.m")
  buildO (pkg.buildDir / "c" / "gui_mac.o") src
    ((← leanHeaders "-isystem") ++ #["-isysroot", sdk])
    #["-std=c11", "-Wall", "-Wextra", "-fobjc-arc", "-fblocks", macosTarget] "cc" getLeanTrace

/-- LeanNES in a native Mac window. Not a default target: `macos-build.sh` builds it. AppKit has the
program's `main`, so that of the root gets the name under which AppKit calls it. -/
lean_exe «leannes-mac» where
  srcDir := "apps"
  root := `LeannesMac
  moreLeancArgs := #["-Dmain=lgtk_appkit_client_main"]
  moreLinkObjs := #[appKit, appKitBridge, macGlue]
  moreLinkArgs := #["-lobjc", "-framework", "AppKit", "-framework", "QuartzCore",
    "-framework", "CoreGraphics", "-framework", "Foundation", "-framework", "CoreFoundation"]
