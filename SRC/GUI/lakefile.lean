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

Both libraries are found by globs, so a new `GUI.*` or `GUITest.*` module needs no line here; a
new executable or C object does. A module is never both a library module and an executable
root: a module that defines `main` gets a C `main`, and two of those in one program do not link.
The roots in `apps/` are the only modules outside the `GUI.` and `GUITest.` prefixes; nothing
imports them. Module names are global across the three packages: lean-gtk owns `LeanGtk.` and
`Tests.`, the emulator `CODE.`, `SPEC.`, `PROOF.` and `Test.`.
-/

package gui where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require nes from "../LEAN"
require «lean-gtk» from "../../deps/lean-gtk"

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

/-- The test runner (`lake exe gui-tests`, `lake test`): every test of `GUITest.registry`.
Needs no display. -/
@[default_target, test_driver]
lean_exe «gui-tests» where
  srcDir := "apps"
  root := `GuiTests
