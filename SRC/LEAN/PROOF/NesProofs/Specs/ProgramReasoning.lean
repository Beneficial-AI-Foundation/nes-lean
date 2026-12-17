import PROOF.NesProofs.Hoare.Examples.Homebrew
import PROOF.NesProofs.Hoare.Logic
import PROOF.NesProofs.Hoare.Rules
import PROOF.NesProofs.Hoare.Tactics
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.ProgramReasoning

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem program_proof_rules_are_sound : NesSpec.program_proof_rules_are_sound := by
  unfold NesSpec.program_proof_rules_are_sound
  exact ⟨@Nes.Hoare.Triple.conseq,
    @Nes.Hoare.Triple.frame,
    @Nes.Hoare.Triple.branch,
    @Nes.Hoare.Triple.loop_branch,
    @Nes.Hoare.Triple.wp_step,
    @Nes.Hoare.Triple.sound⟩

theorem example_programs_are_correct : NesSpec.example_programs_are_correct := by
  unfold NesSpec.example_programs_are_correct
  exact ⟨@Nes.Hoare.ex_lda_sta,
    @Nes.Hoare.Examples.hb_region_ntsc,
    @Nes.Hoare.Examples.hb_region_pal,
    @Nes.Hoare.Examples.hb_region_dendy⟩

end NesProofs
