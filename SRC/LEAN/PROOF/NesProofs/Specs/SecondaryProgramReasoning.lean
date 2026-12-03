import PROOF.NesProofs.Hoare.Rules
import SPEC.NesSpec.SECONDARY_SPECS.ProgramReasoning

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem Triple_loop : NesSpec.Triple_loop :=
  @Nes.Hoare.Triple.loop

theorem Triple_seq : NesSpec.Triple_seq :=
  @Nes.Hoare.Triple.seq

end NesProofs
