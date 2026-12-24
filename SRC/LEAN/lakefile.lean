import Lake

open System Lake DSL

package nes where
  testDriver := "Test"
  version := v!"1.0.0"

/-! ## Layout (SRC/LEAN)

* `CODE/`  the emulator itself (`CODE.Nes.*`, `CODE.Play.Core`, `CODE.Main`): imports neither SPEC nor
  PROOF.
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

/-- The emulator session the players drive (exported to C); no `main`, so the browser build
can link it under its own entry point. -/
lean_lib PlayCore where
  roots := #[`CODE.Play.Core]
