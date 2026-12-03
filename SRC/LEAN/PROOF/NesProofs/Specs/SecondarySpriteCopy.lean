import PROOF.NesProofs.System.Dma
import SPEC.NesSpec.SECONDARY_SPECS.SpriteCopy

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_SYS_2_machine : NesSpec.T_SYS_2_machine :=
  @Nes.System.Proofs.T_SYS_2_machine

end NesProofs
