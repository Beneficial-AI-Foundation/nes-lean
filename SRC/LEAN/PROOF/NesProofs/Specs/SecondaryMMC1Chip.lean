import PROOF.NesProofs.Cart.MMC1
import SPEC.NesSpec.SECONDARY_SPECS.MMC1Chip

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_CART_3_commit_serial : NesSpec.T_CART_3_commit_serial :=
  @Nes.Cart.Mmc1.T_CART_3_commit_serial

theorem T_CART_3_reset_serial : NesSpec.T_CART_3_reset_serial :=
  @Nes.Cart.Mmc1.T_CART_3_reset_serial

end NesProofs
