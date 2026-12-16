import CODE.Nes.Cpu.Micro

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.Refinement.Core`. -/

namespace Nes.Cpu.Proofs.Refinement
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu MicroState
/-- Add `k` cycles to a `runInstr` result. -/
def bump (k : Nat) (r : MicroState × Mem × Nat) : MicroState × Mem × Nat := (r.1, r.2.1, r.2.2 + k)
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu MicroState
/-- Conditional micro-ops (the only ones `skips` can skip). -/
def isCond : MicroOp → Bool
  | .indexFixup | .branchTaken | .branchFixup => true
  | _ => false
end Nes.Cpu.Proofs.Refinement
