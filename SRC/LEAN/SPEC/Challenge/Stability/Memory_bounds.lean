import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.MemoryBounds

namespace NesProofs

/-- For every supported cartridge type and any bank settings, processor reads from $8000 through $FFFF return a byte inside program ROM. Picture-chip reads from $0000 through $1FFF return a byte inside graphics ROM or, when there is none, graphics RAM. The console bus routes these reads to the cartridge. On CNROM with any power-of-two number of 8 KB graphics banks, a bank-select write always selects an existing bank. -/
theorem cartridge_reads_stay_in_bounds : NesSpec.cartridge_reads_stay_in_bounds := sorry

end NesProofs
