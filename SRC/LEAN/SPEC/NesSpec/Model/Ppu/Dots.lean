import CODE.Nes.Ppu.Step

/-! Definitions used to state the specs: runs of the picture-chip dot that the console executes. -/

namespace Nes.Ppu.Proofs
open Nes.Ppu
/-- `dots rd pr n s`: `n` dots of the picture chip the console runs (`Nes.Ppu.dot`, timing and
rendering together), with video-memory reader `rd` and palette reader `pr`. -/
def dots (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) : Nat → State → State
  | 0, s => s
  | n + 1, s => dots rd pr n (Nes.Ppu.dot rd pr s)
end Nes.Ppu.Proofs
