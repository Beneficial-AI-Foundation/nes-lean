# Stability

**Proved here** (each spec's English is in its docstring and in `specs.csv`):

- `NesSpec.cartridge_reads_stay_in_bounds` (MemoryBounds): For every supported cartridge type and any bank settings, the byte a processor read from $8000 to $FFFF returns lies inside the program ROM, and the byte a picture-chip graphics read returns lies inside the graphics ROM or, when there is none, the graphics RAM; the console sends these reads to the cartridge. On CNROM, a bank-select write keeps the bank number within the cartridge's bank mask, and when the graphics data is 8 KB times a power of two it always selects an existing bank. Which byte each read returns is stated by the cartridge-reads spec in Correctness.
- `NesSpec.sound_levels_in_range` (SoundLevels): The sound chip's sample channel always outputs a level between 0 and 127, and for all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel) the exact mixing formula on NESdev's page 'APU Mixer' lies between 0 and 1. The emulator does not run that formula: its output sample takes the current outputs of all five channels and adds the two entries they pick from its two lists of 16-bit mixing levels, capping the sum at 65535, so it saturates and never wraps. Those lists are within half a 16-bit step of the exact formula for the two tone channels and within 0.013 of it for the triangle, noise and sample channels.

**Open obligations (wanted, not proved or not counted):**

- *The emulator never crashes or hangs.* Not proved as a whole. Lean checks every array access,
  and the core has no `partial` functions (a repository rule), but no spec states it. Bounds that
  are proved: cartridge reads stay inside program ROM and graphics ROM or RAM (`cartridge_reads_stay_in_bounds`) and the
  sound levels stay in range (`sound_levels_in_range`).
- *Every instruction finishes within 8 cycles* (`T_CPU_7_boundary_bound`) is proved with the three
  standard axioms, but no spec states it yet. *The stack stays in page 1* (`T_CPU_6_stack_page`) is
  proved, but with `bv_decide` (through `stackAddr_eq_add`; see Correctness/README.md), so it is not counted.
- *The sound path after the mixer.* `sound_levels_in_range` now also states that the emulator's
  16-bit mixer saturates at 65535 and never wraps (through the SECONDARY spec
  `mixing_function_never_overflows`); the downsampler and the WAV/PCM output after it are not covered.
- *Memory use stays bounded.* Not proved.

See Correctness/README.md for the full list of theorems proved with `bv_decide` and not counted.
