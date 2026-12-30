# LeanNES

A NES emulator for your computer, written in Lean 4. Many properties of the emulated console are
proved and checked by Lean; that games run as on a real NES is tested, not proved.
The emulator is a pure state machine; the app LeanNES shows its picture in a window, plays its
sound and reads the keyboard as the control pad. (The repository is called nes-lean.)

## Download and start

LeanNES 1.0.0 is for Mac (Apple silicon), Linux and Windows, from VeriApps. Compare the SHA-256 of
the file you downloaded with the one on the app's page, then install it:

- **Mac:** open `LeanNES-macos-arm64.dmg` and drag LeanNES to Applications, or unzip
  `LeanNES-macos-arm64.zip` and move LeanNES to Applications. Then open LeanNES like any app.
- **Linux:** `sudo apt install ./LeanNES-linux-x86_64.deb`, then start LeanNES from the menu or with
  `leannes`; remove it with `sudo apt remove nes-lean`. Or unpack `LeanNES-linux-x86_64.tar.gz`
  anywhere and run `LeanNES/bin/leannes`.
- **Windows:** run `LeanNES-Setup.exe` (it installs for you alone and needs no administrator; remove
  it in Settings > Apps), then start LeanNES from the Start menu. Or unpack
  `LeanNES-windows-x86_64.zip` and run `LeanNES\LeanNES.exe`. The files are not signed, so Windows
  may say "Windows protected your PC": choose "More info", then "Run anyway".

The window opens on a start screen. **No game is included**: open a game file that you have the
right to use with "Open a Game File…" or File > Open Game (on the Mac you can also drop it on the
app's icon). The start screen links free homebrew games (see "Free games to try" below).

Keys: arrow keys = control pad, X = A, Z = B, Enter = Start, Tab or right Shift = Select,
P = pause, R = reset. The Game menu also pauses, resets and turns the sound off; View changes the
size of the picture. The app does not use the network.

The command-line emulator `nes` comes with the app (`LeanNES/bin/nes` on Linux, `nes.exe` next to
`LeanNES.exe` on Windows, `LeanNES.app/Contents/MacOS/nes` on the Mac); see "Run" below.

## What is verified

- **Proved**, about the Lean functions the emulator runs or about models of parts of it (each spec
  says which): 37 specs in [`specs.csv`](specs.csv). A frame (`Nes.runFrame`, used by `nes run` and
  the players) is a run of single clock steps (`Nes.stepCycle`), and several specs hold for such runs:
  for example, a game cannot change its cartridge data, the clocks stay in step, and the same inputs
  give the same run. The other specs are about parts: the loader (`Cart.load`), the processor and its
  interrupts, the cartridge chips, frame timing, video memory reads and sprite search of the picture
  chip, and the sound units and their mixing. The specs that check whole instructions use a plain
  64 KB memory, not the console's own memory map.
- **Proved**, about the program in the window of `SRC/GUI`
  ([`Requests.lean`](SRC/GUI/GUI/Spec/Requests.lean), not among the 37 specs): whatever the user does,
  it never asks for the clipboard, a notification or a background task; it asks to open only its own
  `https` links, after a click or key on that link; and it asks to read only a game file named on the
  command line, chosen in a file dialog or dropped on the window. This is about what the program asks
  for. The code that carries it out, the C code and lean-gtk's own work are not covered, so it does not
  prove that nothing is sent over the network.
- **Tested, not proved:** agreement with the real console. `lake test` runs nestest, blargg's test
  programs and SingleStepTests cases. It also compares pictures of some homebrew programs with
  fingerprints recorded from this emulator after a look at each picture: that catches changes, but
  it does not show agreement with a real NES.
- **Neither proved nor shown by these tests:** that the picture as a whole is drawn as on a real NES,
  that every game works, and that the app's window, keyboard, sound output and file access are right.
  A release build only compares the app's last picture of one small test program with that of `nes`
  and checks that there was sound.

```mermaid
flowchart LR
  subgraph verified["Verified side: checked Lean proofs"]
    engine["Lean engine, SRC/LEAN/CODE/Nes<br/>Nes.stepCycle (one processor cycle of the console)<br/>and what it calls: processor, picture chip, sound chip,<br/>bus, cartridges; the cartridge loader"]
    specs["Specs, SRC/LEAN/SPEC<br/>37 user-facing specs in specs.csv:<br/>Privacy & Security 2, Stability 2, Correctness 33<br/>plus the helper specs their proofs use"]
    specs -- "state facts about" --> engine
  end
  subgraph trusted["Not verified: trusted"]
    cli["SRC/LEAN/CODE/Main.lean<br/>the nes command line: options, reads the game file,<br/>writes the frame, hash and audio files"]
    players["The app LeanNES (window, keys, sound): SRC/GUI on lean-gtk (Lean and C) on macOS,<br/>SRC/NATIVE (C, Tcl/Tk) on Linux and Windows;<br/>the browser player (WebAssembly, JavaScript)"]
    tools["Lean compiler, C backend and runtime;<br/>C compiler; Emscripten"]
    os["Operating system, hardware, browser"]
  end
  cli -- "calls" --> engine
  players -- "call" --> engine
```

The proofs are about the Lean definitions of the engine. The rest of the picture is trusted:
the code that reads and writes files, opens windows and plays sound, the compilers that turn
the Lean into a binary, and the system that runs it. Each guarantee is one of three kinds:

- **Proved.** A spec in `SRC/LEAN/SPEC` with a proof in `SRC/LEAN/PROOF` that Lean checks and
  that uses only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  [`specs.csv`](specs.csv) lists the 37 user-facing ones in plain English. Theorems whose
  proofs use `bv_decide` add an axiom of their own and are not counted.
- **True by construction.** Facts that follow from how the engine is written, not from a spec.
  The engine is made of pure Lean functions, with no `IO` in their types, so what it computes
  depends only on its inputs and it cannot open a file or a network connection itself. Lean
  accepts a function that is not `partial` only with a termination argument, so every engine
  function terminates. The repository forbids `IO`, `partial`, `unsafe` and `panic!` under
  `CODE/Nes` (checked by review, not by CI).
- **Not covered.** Everything else, including the command line, the players, and the parts of
  the engine no spec talks about (for example the PNG encoder). Each category README lists its
  open obligations: [Privacy & Security](SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/PrivacyAndSecurity/README.md),
  [Stability](SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/Stability/README.md),
  [Correctness](SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/Correctness/README.md). No spec is about
  privacy yet, and that a malformed game file cannot crash the emulator is not proved.
  `lake test` runs nestest, blargg's test ROMs and SingleStepTests cases against the
  emulator; tests are not proofs.

## Layout

`SRC/LEAN` is the Lake project, in three layers:

- `CODE/` — the emulator (`CODE.Nes.*`), the CLI (`CODE/Main.lean`) and the players
  (`CODE/Play*`). It imports neither SPEC nor PROOF, and the executables are built from it alone.
- `SPEC/` — what is proved: every guarantee is a named `def … : Prop` in `NesSpec`, with a
  plain-English description. The ones meant for users are in `SPEC/NesSpec/SPECS_FOR_HUMANS/`
  (Privacy & Security, Stability, Correctness, each with a README of what is and is not proved);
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

## Requirements

- [elan](https://github.com/leanprover/elan); the toolchain is pinned in `SRC/LEAN/lean-toolchain`
  (Lean v4.36.0) and installed automatically on first build. `lean-toolchain` at the repository
  root is a copy of it; CI fails if the two differ.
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

## Free games to try

No game is included. These NES homebrew games are free software, released by their authors
with their source code; download them from the authors' pages:

- **nes15** by Mathew Brenaman (2011), the Fifteen Puzzle. BSD-style licence (in the game's
  `LICENSE` file). It is in the test-ROM collection
  [christopherpow/nes-test-roms](https://github.com/christopherpow/nes-test-roms/tree/95d8f621ae55cee0d09b91519a8989ae0e64753b/nes15-1.0.0)
  that `SRC/scripts/fetch-testdata.sh` fetches, and it is the browser player's built-in demo.
- **Thwaite** by Damian Yerrick, a missile-defence game. GNU GPL version 3 or later (some
  library files under a zlib-like licence). [pinobatch/thwaite-nes](https://github.com/pinobatch/thwaite-nes/releases)
  (`thwaite.nes`), also on <https://pineight.com/nes/>.
- **Concentration Room** by Damian Yerrick, a card-matching game. GNU GPL version 3 or later,
  with an exception that allows copying the unmodified `.nes` file without the source.
  [pinobatch/croom-nes](https://github.com/pinobatch/croom-nes/releases) (`croom.nes`), also
  on <https://pineight.com/nes/>.

## Release builds

`veriapps-build.toml` is the recipe VeriLib builds the downloads from: the app LeanNES with the
command-line emulator `nes`, for Linux x86_64, macOS on Apple silicon and Windows x86_64. The
scripts are in `SRC/packaging` (`linux/build-release.sh`, `macos/release.sh`,
`windows/release.ps1`). Each works offline from pinned source archives and calls
`SRC/packaging/package.py`, which scans for `sorry`, builds CODE, SPEC and PROOF, runs the axiom
audit of `specs.csv` and `lake test`, compiles the app, runs a small test program through the app
and through `nes` and compares their pictures, and packs an archive that is the same on every run.
No game is built in or shipped.

The window around the emulator differs by system:

- **macOS:** `SRC/GUI`, written in Lean on [lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk),
  a GUI toolkit in Lean. Open a game with the button on the start screen, File > Open Game or Cmd+O,
  or drop it on the window. Opening a `.nes` file from the Finder, or dropping it on the app's icon, does not
  work yet.
- **Linux and Windows:** Tcl/Tk 9.0.4, built from its source archive, with `SRC/NATIVE/window.c`,
  `window.tcl` and `audio.c`. The Linux window on lean-gtk is built and tested in CI but not released.

Open Game shows the system's own file dialog: the open panel on macOS, the file dialog of Windows, and on
Linux `zenity` or `kdialog`, whichever the desktop has. On a Linux desktop with neither, LeanNES shows a
simple one of its own.

## Play (live window, keyboard, sound)

The window of `SRC/GUI` builds from source on macOS and Linux. It needs lean-gtk, which this script
puts into `deps/lean-gtk` (`LEAN_GTK_URL` names another address than SSH). From the repository root:

```bash
LEAN_GTK_URL=https://github.com/Beneficial-AI-Foundation/lean-gtk.git bash SRC/scripts/fetch-lean-gtk.sh
```

On macOS, with Apple's Command Line Tools:

```bash
bash SRC/GUI/macos-build.sh && SRC/GUI/.lake/build/macos/leannes
```

On Linux, in `SRC/GUI`; it opens an X11 window, and sound needs PulseAudio or PipeWire:

```bash
lake build leannes && .lake/build/bin/leannes
```

A game file can be given as an argument. Keys: arrows = D-pad, X = A, Z = B, Enter = Start,
Right Shift / Tab = Select, P = pause, R = reset; the View menu changes the size.

### In the browser

The browser player (`SRC/LEAN/CODE/Play/app.c`, on SDL3) runs the same emulator compiled to WebAssembly.
It needs Emscripten (`brew install emscripten`):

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

If you run blargg's `instr_test-v5/all_instrs.nes` in LeanNES, it stops at test 3, "AB ATX #n". This is
deliberate: real chips do not agree on that unofficial opcode (`$AB`), and the emulator follows
SingleStepTests, where blargg's test expects another result. The official instructions are not affected.

## Repository rules

- No `sorry`, `native_decide`, `partial`, `unsafe`, `panic!` or `IO` under `SRC/LEAN/CODE/Nes/`;
  no `sorry` or `native_decide` anywhere in CODE, SPEC or PROOF.
- Spec, layout and release conventions: [AGENTS.md](AGENTS.md).
- No commercial ROMs in the repository, ever.

## License

See [LICENSE](LICENSE).
