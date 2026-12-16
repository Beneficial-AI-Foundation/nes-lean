import PROOF.NesProofs.Ppu.Sprites
import SPEC.NesSpec.SECONDARY_SPECS.Sprites

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem clear_phase : NesSpec.clear_phase :=
  @Nes.Ppu.Proofs.SpriteEval.clear_phase

end NesProofs
