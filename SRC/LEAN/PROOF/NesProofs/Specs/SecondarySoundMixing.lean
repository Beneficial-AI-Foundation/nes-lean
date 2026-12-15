import PROOF.NesProofs.Apu.Mixer
import PROOF.NesProofs.Apu.MixSample
import SPEC.NesSpec.SECONDARY_SPECS.SoundMixing

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_APU_2_max : NesSpec.T_APU_2_max :=
  @Nes.Apu.Proofs.T_APU_2_max

theorem runtime_tables : NesSpec.runtime_tables :=
  @Nes.Apu.Proofs.mixSample_runtime_tables

theorem sample_formula : NesSpec.sample_formula :=
  @Nes.Apu.Proofs.mixSample_formula

theorem sample_wiring : NesSpec.sample_wiring :=
  @Nes.Apu.Proofs.mixSample_wiring

end NesProofs
