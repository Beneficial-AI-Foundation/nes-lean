import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.MemoryBounds

namespace NesProofs

/-- Whatever a game writes to its cartridge's bank-switching registers, every read of program or graphics data lands inside the game's own data, for every supported cartridge type, so a game cannot make the emulator read outside the game file. On CNROM cartridges whose graphics data is a whole power-of-two number of 8 KB banks, bank selection always picks an existing bank. -/
theorem cartridge_reads_stay_in_bounds : NesSpec.cartridge_reads_stay_in_bounds := sorry

end NesProofs
