import SPEC.NesSpec.Model.Cpu.Interrupts

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.InterruptsHijack`. -/

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Run `n` cycles against flat memory with a per-cycle line schedule: cycle `k` (0-based, i.e.
1-based cycle `k + 1`) sees `ls k`. -/
def runSched : Nat → (Nat → IntLines) → Core → Mem → Core × Mem
  | 0, _, c, m => (c, m)
  | n + 1, ls, c, m =>
    let r := c.cycle (ls 0) m
    runSched n (fun k => ls (k + 1)) r.1 r.2
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- NMI line asserted from 1-based cycle `j` on. -/
def hjNmiFrom (j : Nat) (irq : Nat → Bool) : Nat → IntLines :=
  fun k => { nmi := decide (j ≤ k + 1), irq := irq k, reset := false }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- NMI-quiet invariant: the edge latch is clear, the line was asserted last cycle (no new
edge while it stays asserted), no NMI poll latched and no NMI sequence requested. -/
def hjQuiet (c : Core) : Prop :=
  c.ints.nmiPending = false ∧ c.ints.nmiPrev = true ∧ c.ints.pollNmi = false ∧ c.kind ≠ .nmi
end Nes.Cpu.Proofs
