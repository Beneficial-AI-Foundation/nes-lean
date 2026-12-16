import PROOF.NesProofs.Ppu.Vblank
import SPEC.NesSpec.SECONDARY_SPECS.FrameEndSignal

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_PPU_5_retrigger : NesSpec.T_PPU_5_retrigger :=
  @Nes.Ppu.Proofs.T_PPU_5_retrigger

end NesProofs
