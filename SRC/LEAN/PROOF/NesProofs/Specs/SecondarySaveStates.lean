import PROOF.NesProofs.System.SaveState
import SPEC.NesSpec.SECONDARY_SPECS.SaveStates

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_REF_3_roundtrip : NesSpec.T_REF_3_roundtrip :=
  @Nes.System.Proofs.SaveState.T_REF_3_roundtrip

end NesProofs
