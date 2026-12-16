import CODE.Nes.Apu.FrameCounter

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Apu.FrameCounter`. -/

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- 4-step event table (CPU cycle → event byte). -/
def ev4 (n : Nat) : UInt8 :=
  if n = 7457 ∨ n = 22371 then 1 else if n = 14913 ∨ n = 29829 then 3 else 0
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- 5-step event table (CPU cycle → event byte). -/
def ev5 (n : Nat) : UInt8 :=
  if n = 7457 ∨ n = 22371 then 1 else if n = 14913 ∨ n = 37281 then 3 else 0
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- `tick` iterated `k` times. -/
def ticks : Nat → FrameCounter → FrameCounter
  | 0, s => s
  | k + 1, s => (tick (ticks k s)).1
end Nes.Apu.Proofs
