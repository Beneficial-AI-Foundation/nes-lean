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
* `c/`  `gui_mac.m`, what `GUI.MacRun` needs from macOS (only for `leannes-mac`).
* `scripts/`  checks that need a real X server; they start a private one (`x11-hello.sh`);
  `pulse-tone.sh` does the same with a sound server.
* `macos-build.sh`  builds the native Mac program, `leannes-mac` below.

Both libraries are found by globs, so a new `GUI.*` or `GUITest.*` module needs no line here; a
new executable or C object does. A module is never both a library module and an executable
root: a module that defines `main` gets a C `main`, and two of those in one program do not link.
The roots in `apps/` are the only modules outside the `GUI.` and `GUITest.` prefixes; nothing
imports them. Module names are global across the three packages: lean-gtk owns `LeanGtk.` and
`Tests.`, the emulator `CODE.`, `SPEC.`, `PROOF.` and `Test.`.

## Sound

lean-gtk plays the sound (`GUI.Sound`). On Linux that needs no C beyond lean-gtk's socket functions,
which Lake links by itself. On macOS lean-gtk's `c/macos/lgtk_audio.c` calls AudioToolbox; only
`leannes-mac` is linked with it. On Windows it is lean-gtk's `c/win/lgtk_wasapi.c`, which Lake links by itself.

## Windows

lean-gtk's C files for Windows need the clang of MSYS2's CLANG64 (`LGTK_CLANG64`, or `C:/msys64/clang64`). Without it
the programs build, but say that they cannot open a window.

## macOS

The linker that comes with Lean (`ld64.lld`) cannot link Apple's frameworks: it does not look into
Apple's SDK, and the libraries of the SDK are listed there for `arm64e` only, which Apple's own
linker accepts for an `arm64` program and `ld64.lld` does not. So `appleArgs` names the SDK and
Apple's linker; both come with the Command Line Tools. The paths are found when Lake reads this file
and are then kept: after installing or moving the tools run `lake -R build` once.

Only the native program, `leannes-mac`, needs any of this; it exists only on macOS. `leannes`,
`leannes-hello` and `gui-tests` are X11 programs there too, and are linked as any Lean program.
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

/-- What a program needs to be linked with Apple's frameworks. `-w` turns the linker's warnings
off, not its errors: it warns of each of the hundreds of objects that Lean compiles for the macOS it
runs on, and of those of Lean's own libraries (for macOS 15). -/
def appleArgs : Array String :=
  #["--ld-path=" ++ appleLinker, "--sysroot=" ++ sdk,
    "-F" ++ sdk ++ "/System/Library/Frameworks", "-L" ++ sdk ++ "/usr/lib", macosTarget, "-Wl,-w"]

/-- For a release (`lake -R -K compat=FOLDER build`, by `macos-build.sh`): the folder with a `libgmp.a` and a
`libuv.a` for macOS 14, which the linker takes instead of Lean's own, made for macOS 15. -/
def compatArgs : Array String := match get_config? compat with
  | some folder => #["-L" ++ folder]
  | none => #[]

package gui where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require nes from "../LEAN"
require «lean-gtk» from "../../deps/lean-gtk"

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

/-- The window: `GUI.lean` and every module under `GUI/`. -/
@[default_target]
lean_lib GUI where
  globs := #[.andSubmodules `GUI]

/-- The tests and their registry: every module under `GUITest/`. -/
@[default_target]
lean_lib GUITest where
  globs := #[.submodules `GUITest]

/-- One window with the fixed 256×240 test picture of `GUI.Hello`. Needs no emulator. -/
@[default_target]
lean_exe «leannes-hello» where
  srcDir := "apps"
  root := `LeannesHello

/-- LeanNES, the window on lean-gtk, with `--help`, `--version` and `--selftest`: on X11 and on Windows. On
Windows it has no link time and no symbols, so that the same sources give the same file. -/
@[default_target]
lean_exe leannes where
  srcDir := "apps"
  root := `Leannes
  moreLinkArgs := if System.Platform.isWindows then
    #["-Wl,--no-insert-timestamp", "-Wl,--build-id=none", "-Wl,-s", "-Wl,--stack,16777216"] else #[]

/-- The test runner (`lake exe gui-tests`, `lake test`): every test of `GUITest.registry`.
Needs no display. -/
@[default_target, test_driver]
lean_exe «gui-tests» where
  srcDir := "apps"
  root := `GuiTests

meta if System.Platform.isOSX then do

/-- lean-gtk's folder with the C files for macOS. -/
def appKitDir (pkg : Package) : FilePath := pkg.dir / ".." / ".." / "deps" / "lean-gtk" / "c" / "macos"

/-- lean-gtk's AppKit side, compiled as its `scripts/macos-build.sh` does. It has the `main` of the
program, which starts `lgtk_appkit_client_main` on a thread of its own. -/
target appKit pkg : FilePath := do
  -- The message that a Mac without an SDK gets.
  if sdk.isEmpty || appleLinker.isEmpty then
    error "no macOS SDK or no Apple linker found: run `xcode-select --install`, then `lake -R build`"
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_appkit.m") (#["lgtk_appkit.h", "lgtk_ax.inc", "lgtk_menu.inc", "lgtk_drop.inc",
    "lgtk_screen.inc", "lgtk_ime.inc", "lgtk_pointer.inc", "lgtk_pinch.inc"].map fun name : String => dir / name)
  buildO (pkg.buildDir / "c" / "lgtk_appkit.o") src #["-I", dir.toString, "-isysroot", sdk]
    #["-std=c11", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-fobjc-arc", "-fblocks", macosTarget] "cc"

/-- The functions that `GUI.MacRun` declares, compiled as lean-gtk's `scripts/macos-lean.sh` does. -/
target appKitBridge pkg : FilePath := do
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_appkit_lean.c") #[dir / "lgtk_appkit.h"]
  buildO (pkg.buildDir / "c" / "lgtk_appkit_lean.o") src
    ((← leanHeaders "-isystem") ++ #["-I", dir.toString])
    #["-std=c11", "-Wall", "-Wextra", macosTarget] "cc" getLeanTrace

/-- lean-gtk's sound output on macOS, one queue of AudioToolbox for a stream, compiled as its
`scripts/macos-lean.sh` does. -/
target audioQueue pkg : FilePath := do
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_audio.c") #[dir / "lgtk_audio.h"]
  buildO (pkg.buildDir / "c" / "lgtk_audio.o") src #["-I", dir.toString, "-isysroot", sdk]
    #["-std=c11", "-O2", "-Wall", "-Wextra", macosTarget] "cc"

/-- The functions that `LeanGtk.Driver.MacAudio` declares. -/
target audioBridge pkg : FilePath := do
  let dir := appKitDir pkg
  let src ← sourceWithHeaders (dir / "lgtk_audio_lean.c") #[dir / "lgtk_audio.h"]
  buildO (pkg.buildDir / "c" / "lgtk_audio_lean.o") src
    ((← leanHeaders "-isystem") ++ #["-I", dir.toString])
    #["-std=c11", "-O2", "-Wall", "-Wextra", macosTarget] "cc" getLeanTrace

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
  moreLinkObjs := #[appKit, appKitBridge, audioQueue, audioBridge, macGlue]
  moreLinkArgs := compatArgs ++ appleArgs ++ #["-lobjc", "-framework", "AudioToolbox", "-framework", "AppKit",
    "-framework", "QuartzCore", "-framework", "IOSurface", "-framework", "UniformTypeIdentifiers", "-framework", "CoreGraphics", "-framework", "Foundation", "-framework", "CoreFoundation"]
