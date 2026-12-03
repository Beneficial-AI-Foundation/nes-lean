import PROOF.NesProofs.Bus.RomImmutable
import SPEC.NesSpec.SECONDARY_SPECS.ReadOnlyCartridge

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem run_rom : NesSpec.run_rom :=
  @Nes.Cart.Cart.run_rom

end NesProofs
