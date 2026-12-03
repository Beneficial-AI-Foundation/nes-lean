import PROOF.NesProofs.Cpu.Refinement.Prefix
import SPEC.NesSpec.SECONDARY_SPECS.CycleAccurateProcessor

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem prefix_spec : NesSpec.prefix_spec :=
  @Nes.Cpu.Proofs.Refinement.prefix_spec

end NesProofs
