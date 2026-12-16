import Lake

open System Lake DSL

package nes where
  testDriver := "Test"
  version := v!"0.1.0"

/-! ## Layout (SRC/LEAN)

* `CODE/`  the emulator itself (`CODE.Nes.*`, `CODE.Play.Core`, `CODE.Main`, `CODE.Play`): imports
  neither SPEC nor PROOF.
* `SPEC/`  the spec statements (`SPEC.NesSpec.*`) and the definitions used only to state them:
  imports CODE only.
* `PROOF/` everything that exists only to prove the specs (`PROOF.NesProofs.*`): imports SPEC and
  CODE.

Module names start with their folder (no `srcDir`), so every module sits at its module path in
the Lake project, as VeriLib's atomizer expects. The executables are built from CODE only. -/

lean_lib CODE where
  roots := #[`CODE.Nes]
  precompileModules := true

-- SPEC and PROOF are not precompiled: nothing evaluates their code at elaboration time, and
-- compiling every proof module to C and a shared library only slows the build down.
lean_lib SPEC where
  roots := #[`SPEC.NesSpec]

@[default_target] lean_lib PROOF where
  roots := #[`PROOF.NesProofs]

-- Test-suite modules (`Test.*`); the `Test` exe imports them. Lake only builds a module
-- that some lean_lib owns, so the suites live in this library.
lean_lib TestSuite where globs := #[`Test.+]

@[default_target] lean_exe nes where
  root := `CODE.Main
  moreLeancArgs := #["-O3", "-DNDEBUG"]
  -- Windows: no link time and no symbols in the .exe, so the same sources give the same file.
  moreLinkArgs := if System.Platform.isWindows then
    #["-Wl,--no-insert-timestamp", "-Wl,--build-id=none", "-Wl,-s"] else #[]

lean_exe Test where root := `Test.Main

/-! ## `nes-play`: live window (keyboard + sound) over SDL3

Not a default target: `lake build` and CI do not need SDL. Build it with
`lake build nes-play` after installing SDL3 (`brew install sdl3`, `apt install libsdl3-dev`). -/

/-- `pkg-config <flag> sdl3`, split into arguments; empty when SDL3 or pkg-config is absent. -/
def sdl3Flags (flag : String) : IO (Array String) := do
  try
    let out ← IO.Process.output { cmd := "pkg-config", args := #[flag, "sdl3"] }
    if out.exitCode != 0 then return #[]
    return (out.stdout.split Char.isWhitespace).filterMap (fun s =>
      let s := s.toString; if s.isEmpty then none else some s) |>.toArray
  catch _ => return #[]

/-- The emulator session the players drive (exported to C); no `main`, so the browser build
can link it under its own entry point. -/
lean_lib PlayCore where
  roots := #[`CODE.Play.Core]

target playNative.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "CODE" / "Play" / "native.c"
  -- native.c #includes app.c: track it too
  let app ← inputTextFile <| pkg.dir / "CODE" / "Play" / "app.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ (← sdl3Flags "--cflags")
  buildO (pkg.buildDir / "c" / "play_native.o") src weakArgs #["-O2", "-fPIC"]
    (extraDepTrace := do let _ ← app.await; return (← getTrace))

lean_exe «nes-play» where
  root := `CODE.Play
  moreLeancArgs := #["-O3", "-DNDEBUG"]
  moreLinkObjs := #[playNative.o]
  -- macOS: the shim's entry point keeps the main thread for Cocoa (see Play/native.c).
  -- Linux: Lean links with its bundled clang/ld.lld against its own old glibc stubs
  -- (`--sysroot`); a system- or source-built libSDL3.so references newer glibc symbol
  -- versions, resolved by the system glibc at run time, so let shared libraries keep
  -- undefined symbols (as safe-pdf does for Tk).
  moreLinkArgs := run_io do
    let darwin := System.Platform.isOSX
    let linux := !darwin && !System.Platform.isWindows
    return (← sdl3Flags "--libs") ++ (if darwin then #["-Wl,-e,_nes_play_entry"] else #[])
      ++ (if linux then #["-Wl,--allow-shlib-undefined"] else #[])
