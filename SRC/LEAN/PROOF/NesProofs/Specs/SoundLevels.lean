import NesProofs.Apu.Dmc
import NesProofs.Apu.Mixer
import NesSpec.SPECS_FOR_HUMANS.Stability.SoundLevels

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem sound_levels_in_range : NesSpec.sound_levels_in_range := by
  unfold NesSpec.sound_levels_in_range
  exact ⟨@Nes.Apu.Proofs.dmc_output_bounds,
    @Nes.Apu.Proofs.T_APU_2_bounds⟩

end NesProofs
