import CODE.Nes.Cpu.Isa

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.Conformance`. -/

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One SingleStepTests case: registers, listed RAM cells, cycle count. -/
structure HarteCase where
  init : State
  initRam : List (UInt16 × UInt8)
  final : State
  finalRam : List (UInt16 × UInt8)
  cycles : Nat
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- For every memory holding the case's initial cells, `step` yields the final registers, the
final cells and the cycle count. -/
def HarteCase.Holds (c : HarteCase) : Prop :=
  ∀ m : Mem, (∀ cell ∈ c.initRam, m.read cell.1 = cell.2) →
    let r := step c.init m
    r.1 = c.final ∧ (∀ cell ∈ c.finalRam, r.2.1.read cell.1 = cell.2) ∧ r.2.2 = c.cycles
end Nes.Cpu.Proofs
