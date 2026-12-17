import PROOF.NesProofs.System.Clock

/-! T-SYS-1 per cycle: one console clock step moves the picture chip exactly three dots, and
the frame counter counts the at most one wrap to the frame's first dot (from `stepCycle_pos`). -/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus

/-- From a state whose picture-chip counters are in range, one console clock step leaves them
in range, and either moves the picture chip's position (scanline × 341 + dot) on by exactly 3
with the frame counter unchanged, or ends at one of the frame's first three dots with the frame
counter one higher. -/
theorem T_SYS_1_dots (n : Nes) (hv : Valid n.ppu) :
    Valid (Nes.stepCycle n).ppu ∧
    (((Nes.stepCycle n).ppu.scanline.toNat * 341 + (Nes.stepCycle n).ppu.dot.toNat =
        n.ppu.scanline.toNat * 341 + n.ppu.dot.toNat + 3 ∧
        (Nes.stepCycle n).frame = n.frame) ∨
      ((Nes.stepCycle n).ppu.scanline.toNat * 341 + (Nes.stepCycle n).ppu.dot.toNat ≤ 2 ∧
        (Nes.stepCycle n).frame = n.frame + 1)) :=
  stepCycle_pos n hv

end Nes.System.Proofs
