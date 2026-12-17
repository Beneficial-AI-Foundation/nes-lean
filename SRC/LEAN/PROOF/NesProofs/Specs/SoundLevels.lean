import PROOF.NesProofs.Apu.Dmc
import PROOF.NesProofs.Apu.Mixer
import PROOF.NesProofs.Specs.Sound
import SPEC.NesSpec.SPECS_FOR_HUMANS.Stability.SoundLevels

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem sound_levels_in_range : NesSpec.sound_levels_in_range := by
  unfold NesSpec.sound_levels_in_range
  exact ⟨@Nes.Apu.Proofs.dmc_output_bounds,
    @Nes.Apu.Proofs.T_APU_2_bounds,
    mixing_function_never_overflows,
    output_sample_mixes_all_five_channels,
    @Nes.Apu.Proofs.T_APU_2_pulseTable_err,
    @Nes.Apu.Proofs.T_APU_2_tndTable_err⟩

end NesProofs
