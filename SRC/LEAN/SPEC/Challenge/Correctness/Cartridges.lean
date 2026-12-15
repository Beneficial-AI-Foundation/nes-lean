import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Cartridges

namespace NesProofs

/-- The cartridge loader accepts a file made of a well-formed, serialized iNES 1.0 header without a trainer for mapper 0, 1, 2, 3, 4 or 7, followed by exactly the program and graphics data the header announces, provided the program data is nonempty. The cartridge holds exactly those program and graphics bytes. -/
theorem valid_files_load : NesSpec.valid_files_load := sorry

/-- After any sequence of cartridge reads and writes, program and graphics ROM reads return the original data at the location the cartridge chip selects. The console routes those reads to the cartridge. Frames run in clock steps, and outside DMA the processor completes each step using the bus data. On NROM, program addresses count from $8000 and wrap at the program size, so 16 KB appears twice. On CNROM with a power-of-two number of 8 KB graphics banks, a valid selected bank is read directly. For any size the banked address wraps at the end of graphics memory. On MMC3 with a power-of-two number of 8 KB program banks (at least two), $E000–$FFFF always reads the last bank. -/
theorem cartridge_reads : NesSpec.cartridge_reads := sorry

/-- The MMC1 cartridge chip loads its registers as on the real chip (the serial port NESdev documents for MMC1): five writes deliver five data bits, lowest first, into the register chosen by the last write, and change no other register; a write with bit 7 set resets the loading and selects program-bank mode 3, keeping the other control bits and the other registers; a write on the processor cycle right after another register write is ignored, so of a read-modify-write instruction's double write (such as INC $E000) only the first counts. The filter is in the chip's timed write, which is given the processor cycle (cycle 0 means unknown and is never ignored); that the console passes its cycle counter to it is read from the code, not proved here. -/
theorem mmc1_chip : NesSpec.mmc1_chip := sorry

/-- The MMC3 scanline counter models the Sharp revision. It counts rising edges of picture-chip address line A12 after at least 10 dots low. Each counted edge reloads the counter from the latch if the counter is zero or a reload was requested, and otherwise decrements it. A zero result raises an enabled interrupt, even on a reload from zero to zero. Register writes set the latch, request a reload, enable interrupts, or disable and acknowledge them. -/
theorem mmc3_chip : NesSpec.mmc3_chip := sorry

end NesProofs
