import PROOF.NesProofs.Apu.Mixer
import PROOF.NesProofs.Apu.MixSample
import SPEC.NesSpec.SECONDARY_SPECS.SoundMixing

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_APU_2_max : NesSpec.T_APU_2_max :=
  @Nes.Apu.Proofs.T_APU_2_max

theorem emulator_mixing_tables_hold_documented_levels : NesSpec.emulator_mixing_tables_hold_documented_levels :=
  @Nes.Apu.Proofs.mixSample_runtime_tables

theorem mixing_function_never_overflows : NesSpec.mixing_function_never_overflows :=
  @Nes.Apu.Proofs.mixSample_formula

theorem output_sample_mixes_all_five_channels : NesSpec.output_sample_mixes_all_five_channels :=
  @Nes.Apu.Proofs.mixSample_wiring

end NesProofs
