import PROOF.NesProofs.System.FrameRunner
import SPEC.NesSpec.SECONDARY_SPECS.FrameRunner

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem runFrame_steps : NesSpec.runFrame_steps :=
  @Nes.System.Proofs.FrameRunner.runFrame_steps

end NesProofs
