import CODE.Nes.Ppu.Timing

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Ppu.Timing`. -/

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- The counters are in range. -/
def Valid (s : State) : Prop := s.dot.toNat ≤ 340 ∧ s.scanline.toNat ≤ 261
end Nes.Ppu.Proofs
