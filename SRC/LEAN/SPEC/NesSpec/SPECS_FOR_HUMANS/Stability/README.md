# Stability

**Proved here** (each spec's English is in its docstring and in `specs.csv`):

- `NesSpec.cartridge_reads_stay_in_bounds` (MemoryBounds): For every supported cartridge type and any bank settings, the byte a processor read from $8000 to $FFFF returns lies inside the program ROM, and the byte a picture-chip graphics read returns lies inside the graphics ROM or, when there is none, the graphics RAM; the console sends these reads to the cartridge. On CNROM, a bank-select write keeps the bank number within the cartridge's bank mask, and when the graphics data is 8 KB times a power of two it always selects an existing bank. Which byte each read returns is stated by the cartridge-reads spec in Correctness.
- `NesSpec.sound_levels_in_range` (SoundLevels): The sound chip's sample channel always outputs a level between 0 and 127. For all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel), the exact documented mixing formula lies between 0 and 1. That bound is about the exact formula, a reference the emulator does not run: the emulator mixes with 16-bit lookup tables instead.

**Open obligations (wanted, not proved or not counted):**

- *The emulator never crashes or hangs.* Not proved as a whole. Lean checks every array access,
  and the core has no `partial` functions (a repository rule), but no spec states it. Bounds that
  are proved: cartridge reads stay inside program ROM and graphics ROM or RAM (`cartridge_reads_stay_in_bounds`) and the
  sound levels stay in range (`sound_levels_in_range`).
- *Every instruction finishes within 8 cycles* (`T_CPU_7_boundary_bound`) is proved with the three
  standard axioms, but no spec states it yet. *The stack stays in page 1* (`T_CPU_6_stack_page`) is
  proved, but with `bv_decide` (through `stackAddr_eq_add`; see Correctness/README.md), so it is not counted.
- *The emulator's own 16-bit mixer stays in range.* `sound_levels_in_range` bounds the exact
  mixing formula between 0 and 1; the mixer the emulator runs uses 16-bit tables and saturates at
  65535 (`mixing_function_never_overflows`, in Correctness), which is a different statement.
- *Memory use stays bounded.* Not proved.

See Correctness/README.md for the full list of theorems proved with `bv_decide` and not counted.
