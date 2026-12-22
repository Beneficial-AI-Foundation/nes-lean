import CODE.Nes.Cpu.Isa
import CODE.Nes.Cpu.Micro
import PROOF.NesProofs.Cpu.Refinement.SuffixBranch

/-!
# `Nes.Cpu.Proofs.AddressingParts` — T-CPU-5: the real resolver and the cycle-level address steps

## Spec

* `T_CPU_5_resolve_zp`: `resolve` computes `zp,X`, `zp,Y` and `(zp,X)` with `zpIndexed` and
  `zpPtr` from the operand byte at `pc + 1`, and never reports a page crossing for them.
* `T_CPU_5_resolve_rel`: for a branch, `resolve` gives `branchTarget (pc + 2) operand`, and its
  flag is set exactly when the target's page differs from the page of `pc + 2`.
* `T_CPU_5_step_branch_pc`: one `step` of a non-halted CPU on an opcode whose mode is `rel`
  leaves `pc` at that target if the branch condition holds, at `pc + 2` otherwise.
* `T_CPU_5_micro_zp`: the cycle-level micro-ops `zpIndexX`/`zpIndexY` form the address with
  `zpIndexed`, and the high-byte pointer reads (`ptrHi`, `ptrHiY`) read inside page 0.
* `T_CPU_5_micro_abs`: the micro-ops `fetchHiX`, `fetchHiY`, `ptrHiY` form the address and
  page-crossing flag with `absIndexed`.
* `T_CPU_5_micro_branch`: every `rel` opcode runs the three branch micro-ops; `branchFetch`
  moves `pc` on and computes the target and crossing flag; `branchTaken` is skipped when the
  condition fails and `branchFixup` unless the branch is taken across a page; `branchTaken`
  sets the low byte of `pc` and `branchFixup` sets the whole target.

Method: definitional unfolding (`rfl`), `decide +kernel` over the 256 decoder entries for the
table facts, and `exec_branch` from the branch refinement proof.
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu MicroState

/-- `resolve` on the zero-page indexed modes and `(zp,X)`. -/
theorem T_CPU_5_resolve_zp (s : State) (m : Mem) :
    resolve s m .zpx = (zpIndexed (m.read (s.pc + 1)) s.x, false) ∧
    resolve s m .zpy = (zpIndexed (m.read (s.pc + 1)) s.y, false) ∧
    resolve s m .indx = (zpPtr m (m.read (s.pc + 1) + s.x), false) :=
  ⟨rfl, rfl, rfl⟩

/-- `resolve` on the relative mode: the branch target and its page-crossing flag. -/
theorem T_CPU_5_resolve_rel (s : State) (m : Mem) :
    (resolve s m .rel).1 = branchTarget (s.pc + 2) (m.read (s.pc + 1)) ∧
    ((resolve s m .rel).2 = true ↔
      (resolve s m .rel).1.toNat / 256 ≠ (s.pc + 2).toNat / 256) := by
  refine ⟨rfl, ?_⟩
  show (UInt16.hi (branchTarget (s.pc + 2) (m.read (s.pc + 1))) != UInt16.hi (s.pc + 2)) = true ↔
    (branchTarget (s.pc + 2) (m.read (s.pc + 1))).toNat / 256 ≠ (s.pc + 2).toNat / 256
  simp only [bne_iff_ne, ne_eq, ← _root_.UInt8.toNat_inj, UInt16.toNat_hi]

/-- Every opcode whose mode is `rel` is a conditional branch (table fact over all 256 bytes). -/
private theorem addrParts_rel_table : ∀ i : Fin 256, (decodeFin i).mode = .rel →
    Refinement.branchOk (decodeFin i).instr = true ∧ classify (decodeFin i) = .branch := by
  decide +kernel

/-- One `step` of a branch opcode sets `pc` to the target when taken, to `pc + 2` otherwise. -/
theorem T_CPU_5_step_branch_pc (s : State) (m : Mem) (hh : s.halted = false)
    (hrel : (decode (m.read s.pc)).mode = .rel) :
    (step s m).1.pc = if branchCond s (decode (m.read s.pc)).instr
      then branchTarget (s.pc + 2) (m.read (s.pc + 1)) else s.pc + 2 := by
  have hb : Refinement.branchOk (decode (m.read s.pc)).instr = true :=
    (addrParts_rel_table ⟨_, (m.read s.pc).toNat_lt⟩ hrel).1
  simp only [step, hh, Bool.false_eq_true, ↓reduceIte, hrel, resolve]
  rw [Refinement.exec_branch _ hb, hrel]
  cases branchCond s (decode (m.read s.pc)).instr <;> rfl

/-- The cycle-level zero-page steps: indexing with `zpIndexed`, pointer high byte in page 0. -/
theorem T_CPU_5_micro_zp :
    (∀ (ms : MicroState) (v : UInt8),
      (ms.exec .zpIndexX v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.x ∧
      (ms.exec .zpIndexY v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.y) ∧
    (∀ (ms : MicroState), ms.pos ≠ 0 → (ms.curOp = .ptrHi ∨ ms.curOp = .ptrHiY) →
      ms.busOp = .read (zpIndexed (UInt16.lo ms.addr) 1)) := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun ms hpos hop => ?_⟩
  have hp : (ms.pos == 0) = false := by simpa using hpos
  rcases hop with h | h
  · simp only [busOp, hp, Bool.false_eq_true, ↓reduceIte, h]; rfl
  · simp only [busOp, hp, Bool.false_eq_true, ↓reduceIte, h]; rfl

/-- The cycle-level indexed steps compute `(address, crossed)` with `absIndexed`. -/
theorem T_CPU_5_micro_abs (ms : MicroState) (v : UInt8) :
    ((ms.exec .fetchHiX v).addr, (ms.exec .fetchHiX v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.x ∧
    ((ms.exec .fetchHiY v).addr, (ms.exec .fetchHiY v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y ∧
    ((ms.exec .ptrHiY v).addr, (ms.exec .ptrHiY v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y :=
  ⟨rfl, rfl, rfl⟩

/-- The cycle-level branch: its micro-program, the target, the skip rules and the PC writes. -/
theorem T_CPU_5_micro_branch :
    (∀ op : UInt8, (decode op).mode = .rel → uops op = #[.branchFetch, .branchTaken, .branchFixup]) ∧
    (∀ (ms : MicroState) (v : UInt8),
      (ms.exec .branchFetch v).cpu.pc = ms.cpu.pc + 1 ∧
      (ms.exec .branchFetch v).addr = branchTarget (ms.exec .branchFetch v).cpu.pc v ∧
      ((ms.exec .branchFetch v).crossed = true ↔
        (ms.exec .branchFetch v).addr.toNat / 256 ≠ (ms.exec .branchFetch v).cpu.pc.toNat / 256)) ∧
    (∀ (ms : MicroState),
      ms.skips .branchTaken = !branchCond ms.cpu (decode ms.op).instr ∧
      ms.skips .branchFixup = !(branchCond ms.cpu (decode ms.op).instr && ms.crossed)) ∧
    (∀ (ms : MicroState) (v : UInt8),
      (ms.exec .branchTaken v).cpu.pc = UInt16.ofLoHi (UInt16.lo ms.addr) (UInt16.hi ms.cpu.pc) ∧
      (ms.exec .branchFixup v).cpu.pc = ms.addr) := by
  refine ⟨fun op hrel => ?_, fun ms v => ⟨rfl, rfl, ?_⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩
  · have hc := (addrParts_rel_table ⟨_, op.toNat_lt⟩ hrel).2
    rw [Refinement.uops_eq, program]
    rw [show decode op = decodeFin ⟨_, op.toNat_lt⟩ from rfl, hc]
    rw [show decode op = decodeFin ⟨_, op.toNat_lt⟩ from rfl] at hrel
    rw [hrel]
    rfl
  · show (UInt16.hi (branchTarget (ms.cpu.pc + 1) v) != UInt16.hi (ms.cpu.pc + 1)) = true ↔
      (branchTarget (ms.cpu.pc + 1) v).toNat / 256 ≠ (ms.cpu.pc + 1).toNat / 256
    simp only [bne_iff_ne, ne_eq, ← _root_.UInt8.toNat_inj, UInt16.toNat_hi]

end Nes.Cpu.Proofs
