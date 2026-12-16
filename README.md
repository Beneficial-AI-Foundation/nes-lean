# nes-lean

A formally verified NES emulator in Lean 4. The emulator is a pure state machine; the
product is the native binary Lean's C backend produces from it.

## Layout

`SRC/LEAN` is the Lake project, in three layers:

- `CODE/` — the emulator (`CODE.Nes.*`), the CLI (`CODE/Main.lean`) and the players
  (`CODE/Play*`). It imports neither SPEC nor PROOF, and the executables are built from it alone.
- `SPEC/` — what is proved: every guarantee is a named `def … : Prop` in `NesSpec`, with a
  plain-English description. The ones meant for users are in `SPEC/NesSpec/SPECS_FOR_HUMANS/`
  (Security, Privacy, Stability, Correctness, each with a README of what is and is not proved);
  the helper specs are in `SPEC/NesSpec/SECONDARY_SPECS/`.
- `PROOF/` — the proofs (modules `PROOF.NesProofs.*`); the theorem `NesProofs.<name>` proves
  `NesSpec.<name>`.

[`specs.csv`](specs.csv) lists the user-facing specs in plain English, and
`SRC/LEAN/SPEC/DEPENDENCIES.md` shows which spec proofs use which. The web player is in
`SRC/web`, helper scripts in `SRC/scripts`, release packaging in `SRC/packaging`, and the
spec-graph tool in `SRC/TOOLS`. Run every `lake` command below in `SRC/LEAN`.

- [PLAN.md](PLAN.md) — architecture, theorems, milestones, and project decisions.
- [PROGRESS-M0-M7.md](PROGRESS-M0-M7.md) — the finished build: milestones, checklists, benchmarks, gotchas.
- [REVIEW_PLAN.md](REVIEW_PLAN.md) — the plan for answering the reviews of the specs;
  [PROGRESS.md](PROGRESS.md) is its task ledger.
- [docs/release.md](docs/release.md) — releases built, certified and signed by VeriLib.

## Requirements

- [elan](https://github.com/leanprover/elan); the toolchain is pinned in `SRC/LEAN/lean-toolchain`
  (Lean v4.36.0) and installed automatically on first build.
- `git` and `bash` for fetching test data.

## Build

```bash
lake build
```

This builds the CODE, SPEC and PROOF libraries (so it checks every proof) and the `nes`
executable (compiled with `-O3`) at `SRC/LEAN/.lake/build/bin/nes`.

## Run

```bash
.lake/build/bin/nes
```

`nes run <rom.nes>` runs a ROM headless (PNG/PPM frames, frame hashes, WAV audio, scripted
input); `nes --help` lists the options.

## Release builds

`veriapps-build.toml` is the recipe VeriLib builds the downloads from: the headless `nes` for
Linux x86_64, macOS on Apple silicon and Windows x86_64. The scripts are in `SRC/packaging`
(`linux/build-release.sh`, `macos/release.sh`, `windows/release.ps1`). Each one works offline,
scans for `sorry`, builds CODE, SPEC and PROOF, runs the axiom audit of `specs.csv` and
`lake test`, and packs an archive that is the same on every run. `nes-play` is not in the
downloads.

## Play (live window, keyboard, sound)

`nes-play` opens a window, plays the sound, and reads the keyboard as controller 1. It needs
SDL3 (`brew install sdl3`, or `libsdl3-dev`), so it is not built by plain `lake build`:

```bash
lake build nes-play
```

```bash
.lake/build/bin/nes-play testdata/nes-test-roms/nes15-1.0.0/nes15-NTSC.nes   # in SRC/LEAN
```

Keys: arrows = D-pad, X = A, Z = B, Enter = Start, Right Shift / Tab = Select, P = pause,
R = reset, Esc = quit. `--scale N` sets the window size (default 3×). The ROM argument is
optional: you can also drop a `.nes` file onto the window. The player aims at the NTSC rate of
60.0988 frames per second: it runs the frames that are due by the clock, at most four per
callback, and when it falls further behind it drops the backlog rather than catching up
(`SRC/LEAN/CODE/Play/app.c`).

### In the browser

The same player compiles to WebAssembly. It needs Emscripten (`brew install emscripten`):

```bash
SRC/web/build.sh --serve
```

Then open <http://localhost:8000> and pick a ROM. The page's script (`SRC/web/shell.html`)
copies the file you pick into the emulator's in-memory file system; apart from the
site's own files, the only thing it fetches is the built-in demo, and the only thing it
stores is the volume setting.
That is what the source says; no test checks the page's network traffic. The output in
`SRC/LEAN/.lake/web/site/` is a static site. It is built without threads (no `-pthread`),
so it does not need the cross-origin isolation headers that threaded WebAssembly needs; CI
builds it but does not load it in a browser.
`.github/workflows/pages.yml` builds it on every PR and deploys it to GitHub Pages from
`main`.

The page has one built-in demo, nes15 by Mathew Brenaman, which its BSD-style licence lets
us redistribute; the licence ships next to it. The ROM is copied from the fetched test data
and never committed to git. Other games are linked to their authors' official download
pages rather than hosted.

Lean ships no WebAssembly runtime, so the first build fetches the Lean sources for the pinned
version and builds one. It also generates C for the `Init`/`Std` modules the emulator imports.
Later builds reuse all of this; `SRC/web/build.sh` explains each step.

## Test

```bash
lake test
```

`lake test` builds and runs the `Test` driver. Building it also runs the axiom check in
`Test/Axioms.lean`: every theorem in its registry must exist and use only the standard
axioms (no `sorryAx`, no `native_decide`), or the build fails.

Test data (SingleStepTests `nes6502`, `nestest`, blargg's test ROMs) is not in the repo.
Fetch it at pinned commits into the gitignored `SRC/LEAN/testdata/`:

```bash
SRC/scripts/fetch-testdata.sh
```

Pass `--cpu-only` to skip the ~1.2 GB SingleStepTests set.

## Repository rules

- No `sorry`, `native_decide`, `partial`, `unsafe`, `panic!` or `IO` under `SRC/LEAN/CODE/Nes/`;
  no `sorry` or `native_decide` anywhere in CODE, SPEC or PROOF.
- Spec, layout and release conventions: [AGENTS.md](AGENTS.md).
- No commercial ROMs in the repository, ever.

## License

See [LICENSE](LICENSE).
