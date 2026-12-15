import PROOF.NesProofs.Cart.ReadBounds
import PROOF.NesProofs.Specs.SecondaryCartridgeBus
import SPEC.NesSpec.SPECS_FOR_HUMANS.Stability.MemoryBounds

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem cartridge_reads_stay_in_bounds : NesSpec.cartridge_reads_stay_in_bounds := by
  unfold NesSpec.cartridge_reads_stay_in_bounds
  exact ⟨@Nes.Cart.Cart.cpuRead_prg,
    @Nes.Cart.Cart.ppuRead_chrRom,
    @Nes.Cart.Cart.ppuRead_chrRam,
    cart_bus,
    @Nes.Cart.Cnrom.regWrite_bank_le,
    @Nes.Cart.Cnrom.regWrite_bank_lt,
    @Nes.Cart.Cnrom.regWrite_bank_lt_all⟩

end NesProofs
