import CODE.Nes.System.Nes
import SPEC.NesSpec.Model.Ppu.Timing

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.System.Clock`. -/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- The clock invariant: `ppuDots = 3 · cpuCycles`, `apuHalf = cpuCycles`, `cpuOdd` is the
parity of `cpuCycles` (all mod 2⁶⁴). -/
def ClockInv (c : Clock) : Prop :=
  c.ppuDots = 3 * c.cpuCycles ∧ c.apuHalf = c.cpuCycles ∧ c.cpuOdd = (c.cpuCycles % 2 == 1)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- `Clock.tick` iterated. -/
def ticks : Nat → Clock → Clock
  | 0, c => c
  | k + 1, c => ticks k c.tick
end Nes.System.Proofs
