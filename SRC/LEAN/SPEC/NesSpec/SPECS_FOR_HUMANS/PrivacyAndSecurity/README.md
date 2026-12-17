# Privacy & Security

One category, as the VeriApps guide asks ("Privacy & Security", Stability, Correctness). It was
two folders, Security and Privacy, until December 2026; the Privacy folder had no specs, so the
two were merged (decision D10, question Q5 of `PROGRESS.md`). No spec here is about privacy:
the privacy guarantees below are open obligations.

**Proved here** (each spec's English is in its docstring and in `specs.csv`):

- `NesSpec.rejects_non_nes_files` (GameFiles): A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected by the header parser and by the loader `Cart.load` that `nes run` and the players use, so it is never loaded as a game.
- `NesSpec.game_cannot_change_its_cartridge` (GameFiles): Cartridge reads and writes, individual console clock steps, any number of steps and frames with or without sound preserve the original game data and cartridge chip type. A warm reset or a change of controller buttons leaves the entire cartridge unchanged.

**Open obligations (wanted, not proved or not counted):**

Security:

- *A malformed game file cannot crash the emulator or make it misbehave.* Only the signature check is proved
  (`rejects_non_nes_files`), for both the header parser and the loader `Cart.load`. For the positive loading guarantee
  on supported files, see `valid_files_load` in Correctness.
- *The command-line program and the players only read the files the user names.* Not proved: the
  `IO` and C code around the verified core (`CODE/Main.lean`, `CODE/Play*`) has no spec.

Privacy (no spec yet):

- *The emulator sends nothing over the network.* Not proved. The emulator core (`SRC/LEAN/CODE/Nes`)
  is a pure state machine with no `IO` (a repository rule, checked by review, not by a proof), but
  the command-line program (`CODE/Main.lean`) and the players (`CODE/Play*`, `CODE/Play/*.c`) are
  ordinary `IO` and C code, and no spec states what they may do.
- *Nothing is written to a file unless the user asks for it.* Not proved. `nes run` writes the
  frames, hashes and audio the user names on the command line; that this is the only output is
  not stated in Lean.
- *A save state contains only the console state.* Partly covered by `save_then_load_restores_state` (Correctness, Console: the
  save file round-trips to exactly the console state), but no spec says the file holds nothing else
  about the user.

See Correctness/README.md for the full list of theorems proved with `bv_decide` and not counted.
