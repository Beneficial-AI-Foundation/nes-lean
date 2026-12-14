import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Cartridges

namespace NesProofs

/-- After anything the game does, reading program data, or graphics data when the game has graphics ROM, returns the game's original data at the place the cartridge's bank switching selects. On the simplest cartridges (NROM) that place is fixed, and 16 KB of program data appears twice; on CNROM cartridges the selected 8 KB graphics bank is read directly. -/
theorem cartridge_reads : NesSpec.cartridge_reads := sorry

/-- The MMC1 cartridge chip loads its registers as on the real chip: five writes deliver five data bits, lowest first, into the register chosen by the last write, and a write with bit 7 set resets the loading and selects program-bank mode 3. -/
theorem mmc1_chip : NesSpec.mmc1_chip := sorry

/-- The MMC3 cartridge chip's scanline counter behaves as on the real chip: it counts rising edges of picture-chip address line A12 (ignoring edges that come too soon), reloads from its latch at 0 or on request, raises its interrupt when it reaches 0 with interrupts enabled, and its control registers disable, acknowledge and reload it as documented. -/
theorem mmc3_chip : NesSpec.mmc3_chip := sorry

end NesProofs
