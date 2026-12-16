import PROOF.NesProofs.System.Determinism
import SPEC.NesSpec.SECONDARY_SPECS.Replay

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_REF_4_script_prefix : NesSpec.T_REF_4_script_prefix :=
  @Nes.System.Proofs.Determinism.T_REF_4_script_prefix

end NesProofs
