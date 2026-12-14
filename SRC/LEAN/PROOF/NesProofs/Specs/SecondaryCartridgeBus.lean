import PROOF.NesProofs.System.CartBus
import SPEC.NesSpec.SECONDARY_SPECS.CartridgeBus

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem cart_bus : NesSpec.cart_bus :=
  @Nes.System.Proofs.cart_bus

end NesProofs
