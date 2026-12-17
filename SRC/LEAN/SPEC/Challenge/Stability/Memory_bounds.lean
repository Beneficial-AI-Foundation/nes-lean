import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.MemoryBounds

namespace NesProofs

/-- For every supported cartridge type and any bank settings, the byte a processor read from $8000 to $FFFF returns lies inside the program ROM, and the byte a picture-chip graphics read returns lies inside the graphics ROM or, when there is none, the graphics RAM; the console sends these reads to the cartridge. On CNROM, a bank-select write keeps the bank number within the cartridge's bank mask, and when the graphics data is 8 KB times a power of two it always selects an existing bank. Which byte each read returns is stated by the cartridge-reads spec in Correctness. -/
theorem cartridge_reads_stay_in_bounds : NesSpec.cartridge_reads_stay_in_bounds := sorry

end NesProofs
