import PROOF.NesProofs.Hoare.Examples.Homebrew
import PROOF.NesProofs.Hoare.Logic
import PROOF.NesProofs.Hoare.Rules
import PROOF.NesProofs.Hoare.Tactics
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.ProgramReasoning

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem program_reasoning_rules : NesSpec.program_reasoning_rules := by
  unfold NesSpec.program_reasoning_rules
  exact ⟨@Nes.Hoare.Triple.conseq,
    @Nes.Hoare.Triple.frame,
    @Nes.Hoare.Triple.branch,
    @Nes.Hoare.Triple.loop_branch,
    @Nes.Hoare.Triple.wp_step,
    @Nes.Hoare.Triple.sound⟩

theorem example_programs : NesSpec.example_programs := by
  unfold NesSpec.example_programs
  exact ⟨@Nes.Hoare.ex_lda_sta,
    @Nes.Hoare.Examples.hb_classify_ntsc,
    @Nes.Hoare.Examples.hb_classify_pal,
    @Nes.Hoare.Examples.hb_classify_dendy⟩

end NesProofs
