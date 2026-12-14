# Stability

**Proved here** (each spec's English is in its docstring and in `specs.csv`):

- `NesSpec.cartridge_reads_stay_in_bounds` (MemoryBounds): Whatever a game writes to its cartridge's bank-switching registers, every read of program or graphics data lands inside the game's own data, for every supported cartridge type, so a game cannot make the emulator read outside the game file. On CNROM cartridges whose graphics data is a whole power-of-two number of 8 KB banks, bank selection always picks an existing bank.
- `NesSpec.sound_levels_in_range` (SoundLevels): The sound output never goes out of range: the sample channel's level is always between 0 and 127, and for all channel levels in their ranges the mixed output lies between 0 and 1.

**Open obligations (wanted, not proved or not counted):**

- *The emulator never crashes or hangs.* Not proved as a whole. Lean checks every array access,
  and the core has no `partial` functions (a repository rule), but no spec states it. Bounds that
  are proved: cartridge reads stay inside the game data (`cartridge_reads_stay_in_bounds`) and the
  sound levels stay in range (`sound_levels_in_range`).
- *Every instruction finishes within 8 cycles* (`T_CPU_7_boundary_bound`) is proved with the three
  standard axioms, but no spec states it yet. *The stack stays in page 1* (`T_CPU_6_stack_page`) is
  proved, but with `bv_decide` (through `stackAddr_eq_add`; see Correctness/README.md), so it is not counted.
- *Memory use stays bounded.* Not proved.

See Correctness/README.md for the full list of theorems proved with `bv_decide` and not counted.
