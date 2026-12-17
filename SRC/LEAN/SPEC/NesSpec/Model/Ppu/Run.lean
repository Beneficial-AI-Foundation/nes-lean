import CODE.Nes.Ppu.Types

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Ppu.Shifter`. -/

namespace Nes.Ppu.Proofs
open Nes.Ppu
/-- `f` applied `n` times. -/
def run (f : State → State) : Nat → State → State
  | 0, s => s
  | n + 1, s => f (run f n s)
end Nes.Ppu.Proofs
