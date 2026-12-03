import PROOF.NesProofs.Cart.Banks
import PROOF.NesProofs.Cart.MMC3
import SPEC.NesSpec.SPECS_FOR_HUMANS.Stability.MemoryBounds

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem cartridge_reads_stay_in_bounds : NesSpec.cartridge_reads_stay_in_bounds := by
  unfold NesSpec.cartridge_reads_stay_in_bounds
  exact ⟨@Nes.Cart.MapperState.prgOffset_lt,
    @Nes.Cart.MapperState.chrOffset_lt,
    @Nes.Cart.Cnrom.prgOffset_lt,
    @Nes.Cart.Cnrom.chrOffset_lt,
    @Nes.Cart.Mmc3.prgOffset_lt,
    @Nes.Cart.Mmc3.chrOffset_lt,
    @Nes.Cart.Cnrom.regWrite_bank_le,
    @Nes.Cart.Cnrom.regWrite_bank_lt⟩

end NesProofs
