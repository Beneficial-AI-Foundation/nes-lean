# Security

**Proved here** (each spec's English is in its docstring and in `specs.csv`):

- `NesSpec.rejects_non_nes_files` (GameFiles): A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected by the header parser and by the loader `Cart.load` that `nes run` and the players use, so it is never loaded as a game.
- `NesSpec.game_cannot_change_its_cartridge` (GameFiles): Nothing a game does can change the game data it was loaded from or the type of its cartridge: every write by the processor or the picture chip to the cartridge leaves the read-only game data unchanged, and so does any sequence of reads and writes.

**Open obligations (wanted, not proved or not counted):**

- *A malformed game file cannot crash the emulator or make it misbehave.* Only the signature check is proved
  (`rejects_non_nes_files`), for both the header parser and the loader `Cart.load`. That a well-formed header, written and read back, is unchanged
  is proved with the three standard axioms (`parse_serialize`), but no spec states it yet (task 2.6).
- *The command-line program and the players only read the files the user names.* Not proved: the
  `IO` and C code around the verified core (`CODE/Main.lean`, `CODE/Play*`) has no spec.

See Correctness/README.md for the full list of theorems proved with `bv_decide` and not counted.
