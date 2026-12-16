import SPEC.NesSpec.Model.Cpu.Interrupts
import SPEC.NesSpec.Model.Cpu.InterruptsHijack

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.InterruptsLatency`. -/

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- `MicroState.skips` as a function of the decoded entry, `crossed` and the branch condition. -/
def latSkip (e : Entry) (cr cond : Bool) : MicroOp → Bool
  | .indexFixup => e.pageCross && !cr
  | .branchTaken => !cond
  | .branchFixup => !(cond && cr)
  | _ => false
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Micro-ops that (may) change `crossed`. -/
def latSets : MicroOp → Bool
  | .fetchHiX | .fetchHiY | .ptrHiY | .branchFetch => true
  | _ => false
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Cycles completed when the next micro-op is `prog[p-1]`: the opcode fetch plus the
non-skipped micro-ops before it. -/
def latCnt (prog : MicroProgram) (e : Entry) (p : Nat) (cr cond : Bool) : Nat :=
  1 + ((prog.toList.take (p - 1)).filter (fun u => !latSkip e cr cond u)).length
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Reachable abstract positions: in range, not on a skipped micro-op, `crossed` only after a
setter. -/
def latJ (prog : MicroProgram) (e : Entry) (p : Nat) (cr cond : Bool) : Bool :=
  1 ≤ p && p ≤ prog.size && !latSkip e cr cond (prog.getD (p - 1) .jamHalt) &&
    (!cr || (prog.toList.take (p - 1)).any latSets)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Invariant of a core in the middle of an ordinary (non-JAM) instruction, with no assumption
on the NMI detector (`LatInv` without `pend`/`poll`/`br`). -/
structure LatMid (c : Core) : Prop where
  kind : c.kind = .none
  halted : c.ms.cpu.halted = false
  nojam : classify (decode c.ms.op) ≠ .jam
  j : latJ (uops c.ms.op) (decode c.ms.op) c.ms.pos.toNat c.ms.crossed
    (branchCond c.ms.cpu (decode c.ms.op).instr) = true
  cnt : c.cyc = (latCnt (uops c.ms.op) (decode c.ms.op) c.ms.pos.toNat c.ms.crossed
    (branchCond c.ms.cpu (decode c.ms.op).instr)).toUInt8
  le : latCnt (uops c.ms.op) (decode c.ms.op) c.ms.pos.toNat c.ms.crossed
    (branchCond c.ms.cpu (decode c.ms.op).instr) ≤ c.ms.pos.toNat
  rst : c.ints.resetPending = false
  ip : c.ms.intPending = false
end Nes.Cpu.Proofs
