import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Cartridges

namespace NesProofs

/-- The cartridge loader accepts a file made of a well-formed, serialized iNES 1.0 header without a trainer for mapper 0, 1, 2, 3, 4 or 7, followed by exactly the program and graphics data the header announces, provided the program data is nonempty. The cartridge holds exactly those program and graphics bytes. -/
theorem valid_files_load : NesSpec.valid_files_load := sorry

/-- After any sequence of cartridge reads and writes, a processor read from $8000 upward returns the game's original program byte, and a picture-chip read the original graphics ROM byte (when the game has graphics ROM), at the place the cartridge's current bank settings select; the console sends these reads to the cartridge, runs each frame as clock steps and, outside memory copies, gives the processor the data on the bus. Which byte that is: on NROM, the program byte counted from $8000, wrapping at the program size (so 16 KB of program appears twice); on CNROM, the graphics byte at the selected 8 KB bank plus the address, wrapping at the end of graphics memory; on MMC3 with a power-of-two number of 8 KB program banks (at least two), $E000 to $FFFF reads the last bank. Other bank layouts (MMC1, UxROM, AxROM) are not pinned down, and with 24 KB of CNROM graphics no bank-select write reaches the middle bank (Correctness README, Cartridge scope). -/
theorem cartridge_reads_return_original_bytes : NesSpec.cartridge_reads_return_original_bytes := sorry

/-- The MMC1 cartridge chip loads its registers one bit per write, as NESdev documents for the real chip: starting with nothing loaded, five writes of values below $80 deliver five data bits, lowest first, into the register chosen by the fifth write's address and change no other register. A write of $80 or more empties the load and selects program-bank mode 3, keeping the other control settings and the other registers. When the chip is told the processor cycle (0 means unknown and never filters), a write on the cycle right after the previous register write is ignored, so of the two back-to-back writes of an instruction such as INC $E000 only the first counts; that the console tells it its cycle counter is read from the code, not proved here. -/
theorem mmc1_loads_registers_one_bit_per_write : NesSpec.mmc1_loads_registers_one_bit_per_write := sorry

/-- The MMC3 cartridge chip's line counter is modelled on the Sharp revision: it counts a rise of the picture chip's address line A12 only after the line has been low for at least 10 dots, and a rise that comes sooner, or the line staying high, changes nothing. Each counted rise reloads the counter from its reload value when the counter is zero or a reload was requested, and otherwise counts down by one; a zero result raises the interrupt if it is enabled, even on a reload from zero to zero. Register writes set the reload value, request a reload, enable the interrupt, or disable it and clear any pending one; the MMC3A revision's interrupt behaviour is not modelled (Correctness README, Cartridge scope). -/
theorem mmc3_line_counter_follows_sharp_revision : NesSpec.mmc3_line_counter_follows_sharp_revision := sorry

end NesProofs
