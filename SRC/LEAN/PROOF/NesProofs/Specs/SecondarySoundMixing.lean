import PROOF.NesProofs.Apu.Mixer
import SPEC.NesSpec.SECONDARY_SPECS.SoundMixing

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_APU_2_max : NesSpec.T_APU_2_max :=
  @Nes.Apu.Proofs.T_APU_2_max

end NesProofs
