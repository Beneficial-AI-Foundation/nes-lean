# nes-lean: instructions for Claude

@AGENTS.md

AGENTS.md above holds the layout and spec conventions. This file adds what the `/next-wave`
loop needs (its Appendix B). The original build loop (`/nes-loop`, milestones M0–M7) is
finished; its ledger is archived as `PROGRESS-M0-M7.md` and is read-only.

## Ledger and design document

- The ledger that `/next-wave` calls `progress.md` is **`PROGRESS.md`** (repository root).
- The design document for the current work is **`REVIEW_PLAN.md`** (the response to the
  three spec reviews of commit `359e024`). `PLAN.md` remains the emulator's own design
  document: cite it for architecture, never change it from a wave.
- The design document for ledger phases W0 to W6 (moving the window to lean-gtk) is
  **`GUI_PLAN.md`**. In those phases "row n" is a row of its section 4 and "D-a" to "D-g"
  are its section 3.
- Reusable lessons go to the ledger's Gotchas. A design change goes to the ledger's
  Decisions first, and into `REVIEW_PLAN.md` or `GUI_PLAN.md` only if the human agrees.

## Commands

There are two Lake projects: `SRC/LEAN` (the emulator, its specs and proofs) and `SRC/GUI`
(the window on lean-gtk; see "The GUI package" below). Run each `lake` command in the
folder the table names.

| What | Command | Run from |
|---|---|---|
| Build | `lake build` | `SRC/LEAN` |
| Test (includes the axiom registry in `Test/Axioms.lean`) | `lake test` | `SRC/LEAN` |
| Test data, once per checkout (about 1.2 GB, gitignored) | `bash SRC/scripts/fetch-testdata.sh` | root |
| Single-file check (the file's imports must already be built) | `lake env lean <File.lean>` | `SRC/LEAN` |
| Guard 1: no `sorry`, no native-decide tactic | the two `grep` commands of `.github/workflows/ci.yml` | root |
| Guard 2: every spec in specs.csv is proved with the three standard axioms | `python3 ../packaging/check_axioms.py ../../specs.csv NesProofs PROOF.NesProofs` | `SRC/LEAN` |
| Guard 3: specs.csv matches the docstrings | `python3 SRC/TOOLS/make_specs_csv.py \| diff - specs.csv` | root |
| Guard 4: the spec graph is current | `lake env lean --run ../TOOLS/SpecGraph.lean \| diff - SPEC/dependencies.json` | `SRC/LEAN` |
| lean-gtk, once per checkout (pinned commit, into the gitignored `deps/lean-gtk`) | `bash SRC/scripts/fetch-lean-gtk.sh` | root |
| GUI build (lean-gtk must be fetched) | `lake build` | `SRC/GUI` |
| GUI tests (no display and no sound device needed) | `lake exe gui-tests` | `SRC/GUI` |
| GUI single-file check | `lake env lean <File.lean>` | `SRC/GUI` |

Guard 1 matches comments too: never write the banned tactic names in prose under
`SRC/LEAN/CODE`, `SPEC` or `PROOF`.

A new or re-proved theorem counts only when `#print axioms` shows nothing beyond `propext`,
`Classical.choice`, `Quot.sound`. Quote that output in the task report.

## Builds and worktrees

- Concurrent builds in one checkout are **not** safe. Only the orchestrator builds, tests or
  runs executables in the main checkout.
- Every task that touches Lean files is `wt` (its own git worktree), because a proof is
  checked only by building it and its importers.
- `SRC/LEAN` has no Lake dependencies, so a worktree needs no download. To avoid a cold
  build, copy the main checkout's build directory into the worktree before the first
  build: `cp -Rc <main>/SRC/LEAN/.lake <worktree>/SRC/LEAN/.lake` (`-c` clones on APFS; on
  Linux use `cp -R --reflink=auto`). Lake rebuilds only what the task changed and what
  imports it. A cold build is 434 jobs, about 5 minutes on the development Mac.
- A change to a file under `CODE/` rebuilds everything that imports it. Keep CODE edits to
  the tasks that own them, and never change emulator behaviour from a spec task.
- A worktree for a task in `SRC/GUI` changes nothing under `SRC/LEAN` and nothing in
  lean-gtk, so it links the main checkout's two builds instead of copying them:
  `mkdir -p deps && ln -s <main>/deps/lean-gtk deps/lean-gtk` and
  `ln -s <main>/SRC/LEAN/.lake SRC/LEAN/.lake`. `lake build` in the worktree's `SRC/GUI` then
  takes seconds. The second link shows as untracked: add files by name, never `git add -A`.
- A build in `SRC/GUI` also builds what it imports from the emulator, inside
  `SRC/LEAN/.lake`, and from lean-gtk, inside `deps/lean-gtk/.lake` (Lake builds a path
  dependency in its own folder). With the links above those two folders are shared: a task
  whose build would write there (the first import of a lean-gtk module that nobody has
  built) is not safe beside another one. The orchestrator builds what a wave needs from
  lean-gtk in the main checkout before the wave starts, and builds nothing there while
  linked worktrees are building.

## Lean MCP (`lean-lsp`)

- Every session in this repo, and every subagent, has the `lean-lsp` MCP server
  (`lean-lsp-mcp`, pinned in `.mcp.json`, with `LEAN_PROJECT_PATH=SRC/LEAN`; needs `uv`). Claude
  Code asks once per machine to approve a project's MCP servers; until it is approved,
  `claude mcp get lean-lsp` shows "Pending approval" and the tools are absent.
  Use it for all Lean work instead of guessing or rereading files: `lean_goal`/`lean_term_goal`
  for the proof state at a line, `lean_diagnostic_messages` after every edit, `lean_hover_info`
  and `lean_declaration_file` for signatures, `lean_local_search` for lemma names,
  `lean_multi_attempt` to try several tactics at once, `lean_file_outline` for a file's
  declarations.
- Pass **absolute** file paths. In a git worktree they must point inside that worktree, or the
  server reads the main checkout's copy. The worktree's `SRC/LEAN/.lake` must exist (copy it as
  above) or the server starts a cold build there. The server also serves files of `SRC/GUI`.
- `lean_build` is disabled on purpose (concurrent builds in one checkout are not safe). The LSP is
  for iterating; it does not replace the verification commands (`lake env lean <file>`,
  `lake build`, `lake test`, the guards), whose output is what a report quotes.
- The online search tools (`lean_loogle`, `lean_leansearch`, `lean_leanfinder`,
  `lean_hammer_premise`) need hosts the sandbox firewall blocks (403). If one fails, fall back to
  `lean_local_search` and `exact?`/`apply?` through `lean_multi_attempt`; do not retry it.
- If the tools are missing (`uvx` absent, server failed to start), say so in your report and work
  with `lake env lean` as before.

## Shared files

Subagents in a worktree may edit these; conflicts in them are cheap to resolve, so two `wt`
tasks may overlap on them in one wave:

- umbrella modules: `SRC/LEAN/CODE/Nes.lean`, `SPEC/NesSpec.lean`, `PROOF/NesProofs.lean`,
  `PROOF/NesProofs/Specs.lean`;
- a group file `SPEC/NesSpec/SPECS_FOR_HUMANS/<Category>/<Group>.lean` (`<Category>` is
  `PrivacyAndSecurity`, `Stability` or `Correctness`) and its proof file
  `PROOF/NesProofs/Specs/<Group>.lean`, when the tasks edit different PRIMARY specs in it;
- the test registries `Test/Main.lean` and `Test/Axioms.lean`;
- in the GUI package: `SRC/GUI/lakefile.lean`, the umbrella `SRC/GUI/GUI.lean` and the test
  registry `SRC/GUI/GUITest/Registry.lean`.

Only the orchestrator edits the generated or summarising files, at the close of each
phase: `specs.csv`, `SRC/LEAN/SPEC/dependencies.json`, `SRC/LEAN/SPEC/DEPENDENCIES.md`, the
category `README.md` files, `PROGRESS.md`. Subagents report the lines they need there.

## Conventions for the review work

These add to AGENTS.md and are explained in `REVIEW_PLAN.md` section 3.

- A replacement **conjoins** new parts onto a PRIMARY spec. A part is removed only when the
  ledger's Decisions list names it. Never weaken a statement to make it provable: if a part
  cannot be proved as stated, leave it out, record the obstacle under the task, and split
  the task.
- New parts are `def _root_.NesSpec.Parts.<primary>.<part> : Prop` in the primary's group
  file, with a one-line English docstring, as the existing parts are. A statement that
  several primaries conjoin is a SECONDARY spec in `SECONDARY_SPECS/`.
- New proofs go in new files under `PROOF/NesProofs/<Area>/`, with helper names prefixed
  per file or `private` (parallel proof files have clashed on top-level names before).
- When a spec's Lean changes, change its English docstring in the same task so the two say
  the same thing. English that names real hardware says which documented behaviour is
  meant, and says what is not modelled.
- No emulator behaviour changes. A review finding that the code differs from hardware is
  answered by saying so in the English and in the category README, unless the ledger has a
  Decisions entry that says to change the code.

## The GUI package (`SRC/GUI`)

Phases W0 to W6 move the LeanNES window from Tcl/Tk to lean-gtk, a GUI toolkit written in
Lean. Read `GUI_PLAN.md` before any task there. These rules hold in every W phase:

- No file under `SRC/LEAN/CODE/Nes`, `SPEC` or `PROOF` changes, and `SRC/LEAN` takes no Lake
  dependency. `SRC/GUI` requires `SRC/LEAN` (package `nes`) and lean-gtk by path, never the
  other way round. Nothing in `SRC/GUI` is a spec of `specs.csv` or part of the
  certificate's module list.
- lean-gtk is used at the commit that `SRC/scripts/fetch-lean-gtk.sh` pins and is never
  edited from here: a missing piece is a Blocked entry in the ledger that names it. The
  script's default address is SSH; `LEAN_GTK_URL` names another one (an https address or a
  local clone).
- The Tcl/Tk app (`SRC/NATIVE/window.c` and `window.tcl`) keeps building and passing its
  packaging self-test until phase W5. Its sound is C, `SRC/NATIVE/audio.c`, which
  includes no Tcl, Tk or Lean header. The lean-gtk app plays through lean-gtk (`GUI.Sound`).
- Modules are `GUI.*` (the window) and `GUITest.*` (its tests). Both libraries are found by
  globs, so a new module needs no line in the lakefile; a new executable or C object does.
  The executables' root modules are in `SRC/GUI/apps/`: a `main` and nothing else. lean-gtk
  owns the prefixes `LeanGtk.` and `Tests.`.
- A test is a `GUITest.Case` in a file under `SRC/GUI/GUITest/`, its `import` and one line
  in `GUITest/Registry.lean`. Tests need no display and open no sound device. What needs a
  real X server runs on a private one (`xvfb-run -a`), never on the session's display; what needs
  a sound server runs on a private one too (`SRC/GUI/scripts/pulse-tone.sh`).
- `sorry` is not allowed in `SRC/GUI` either. A theorem there (task W2.9) is reported with
  its `#print axioms` output, like any other.

## Attribution

Commits end with the `Co-Authored-By` line and PR bodies with the generated-with line that
the session's instructions give.
