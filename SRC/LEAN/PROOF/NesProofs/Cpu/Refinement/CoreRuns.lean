import CODE.Nes.Cpu.Core
import PROOF.NesProofs.Cpu.Refinement.Core

/-!
# `Nes.Cpu.Proofs.Refinement.CoreRuns` — the clocked core runs `microStep` on flat memory

## Spec

* `core_runs_microStep`: from the boundary `Core.ofState s` of a running processor, on flat
  memory with the interrupt lines idle, the clocked core (`Core.runCycles`, what the console
  clocks) run for `microStep`'s cycle count ends at an instruction boundary with `microStep`'s
  registers and memory.

## Proof

For every opcode at once, not per instruction class:

* `CoreRuns.Good c`: the detectors are idle (`IntState.init`), no interrupt is requested, the
  vector latch is `$FFFE` and the sequence kind is `none` or `brk`. With idle lines every cycle
  keeps `Good`, and the core's micro-machine takes exactly the micro-machine's cycle
  (`complete_good`): sampling idle lines leaves `IntState.init` unchanged, the BRK vector fetch
  writes back `$FFFE`, and the boundary decision is `none`.
* `runInstr_iter`: `runInstr` is `iter` (k cycles of `MicroState.cycle`) for its cycle count.
* `runInstr_ends`: no program is longer than 7 micro-ops and each cycle moves `pos` forward or
  to 0, so 8 cycles from a non-halted boundary end at a boundary.
-/

set_option linter.unusedSimpArgs false

namespace Nes.Cpu.Proofs.Refinement.CoreRuns
open Nes Nes.Cpu MicroState

/-- `k` cycles of the micro-machine against flat memory. -/
def iter : Nat → MicroState → Mem → MicroState × Mem
  | 0, ms, m => (ms, m)
  | k + 1, ms, m => iter k (ms.cycle m).1 (ms.cycle m).2

theorem runInstr_iter (f : Nat) (ms : MicroState) (m : Mem) :
    iter (runInstr f ms m).2.2 ms m = ((runInstr f ms m).1, (runInstr f ms m).2.1) := by
  induction f generalizing ms m with
  | zero => rfl
  | succ f ih =>
    rw [runInstr_succ]
    split
    · rfl
    · simp only [bump]
      exact ih _ _

theorem uops_size_le (op : UInt8) : (uops op).size ≤ 7 := by
  have h : ∀ i : Fin 256, (uopTable.get i).size ≤ 7 := by decide +kernel
  exact h ⟨op.toNat, op.toNat_lt⟩

theorem uops_size_pos (op : UInt8) : 1 ≤ (uops op).size := by
  have h : ∀ i : Fin 256, 1 ≤ (uopTable.get i).size := by decide +kernel
  exact h ⟨op.toNat, op.toNat_lt⟩

theorem advance_spec (ms : MicroState) :
    ms.advance.op = ms.op ∧
    (ms.advance.pos = 0 ∨
      (ms.pos.toNat < ms.advance.pos.toNat ∧ ms.advance.pos.toNat ≤ (uops ms.op).size)) := by
  have hs := uops_size_le ms.op
  constructor
  · simp only [advance]
  simp only [advance]
  generalize (uops ms.op) = prog at hs ⊢
  generalize ms.pos = p
  repeat' split
  all_goals first | exact Or.inl rfl | (right; simp; omega)

theorem cycle_fst (ms : MicroState) (m : Mem) : ∃ v, (ms.cycle m).1 = ms.complete v := by
  unfold cycle
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem complete_spec (ms : MicroState) (v : UInt8) (hp : ms.pos ≠ 0) :
    (ms.complete v).op = ms.op ∧
    ((ms.complete v).pos = 0 ∨
      (ms.pos.toNat < (ms.complete v).pos.toNat ∧
        (ms.complete v).pos.toNat ≤ (uops ms.op).size)) := by
  have h := advance_spec (ms.exec ms.curOp v)
  simp only [exec_op, exec_pos] at h
  simp only [complete, hp, beq_iff_eq, ↓reduceIte]
  exact h

theorem runInstr_ends (f : Nat) (ms : MicroState) (m : Mem) (hp : ms.pos ≠ 0)
    (hle : ms.pos.toNat ≤ (uops ms.op).size) (hf : (uops ms.op).size + 1 ≤ ms.pos.toNat + f) :
    (runInstr f ms m).1.pos = 0 := by
  induction f generalizing ms m with
  | zero => omega
  | succ f ih =>
    rw [runInstr_succ]
    split
    · rename_i h; simpa using h
    · rename_i h
      simp only [bump]
      obtain ⟨v, hv⟩ := cycle_fst ms m
      have hc := complete_spec ms v hp
      rw [← hv] at hc
      have h' : (ms.cycle m).1.pos ≠ 0 := by simpa using h
      rcases hc with ⟨hop, h0 | ⟨hlt, hle'⟩⟩
      · exact absurd h0 h'
      · exact ih _ _ h' (by rw [hop]; exact hle') (by rw [hop]; omega)

theorem microStep_ends (s : State) (m : Mem) (h : s.halted = false) :
    (runInstr maxCycles (ofState s) m).1.pos = 0 := by
  show (runInstr (7 + 1) (ofState s) m).1.pos = 0
  rw [runInstr_fetch _ _ _ h]
  simp only [bump]
  have hs := uops_size_le (m.read s.pc)
  have h2 : (uops (fetched s (m.read s.pc)).op).size + 1 ≤
      (fetched s (m.read s.pc)).pos.toNat + 7 := by
    show (uops (m.read s.pc)).size + 1 ≤ (1 : UInt8).toNat + 7
    simp only [UInt8.toNat_one]; omega
  have h1 : (fetched s (m.read s.pc)).pos.toNat ≤ (uops (fetched s (m.read s.pc)).op).size := by
    show (1 : UInt8).toNat ≤ (uops (m.read s.pc)).size
    simp only [UInt8.toNat_one]; exact uops_size_pos _
  exact runInstr_ends 7 _ m (by simp [fetched]) h1 h2

/-! ## The core with idle lines -/

/-- Detectors idle, no interrupt requested, vector `$FFFE`, kind `none` or `brk`. -/
def Good (c : Core) : Prop :=
  c.ints = IntState.init ∧ c.ms.intPending = false ∧ c.ms.vec = 0xFFFE ∧
    (c.kind = .none ∨ c.kind = .brk)

theorem exec_vec (ms : MicroState) (u : MicroOp) (v : UInt8) : (ms.exec u v).vec = ms.vec := by
  cases u <;> simp only [MicroState.exec] <;> split <;> rfl

theorem exec_intPending (ms : MicroState) (u : MicroOp) (v : UInt8) :
    (ms.exec u v).intPending = ms.intPending := by
  cases u <;> simp only [MicroState.exec] <;> split <;> rfl

theorem complete_latches (ms : MicroState) (v : UInt8) (hi : ms.intPending = false)
    (hv : ms.vec = 0xFFFE) :
    (ms.complete v).intPending = false ∧ (ms.complete v).vec = 0xFFFE := by
  unfold complete
  split
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨hi, hv⟩
    · simp [hi]
  · simp only [advance, exec_vec, exec_intPending, hi, hv, and_self]

theorem sample_init (iFlag poll : Bool) :
    IntState.init.sampleCycle Core.idle iFlag poll = IntState.init := by
  cases poll <;> simp [IntState.sampleCycle, IntState.init, Core.idle]

theorem boundary_init (x : MicroState) (cyc : UInt8) (k : IntKind) (ib : Bool) :
    Core.boundary { ms := x, ints := IntState.init, cyc := cyc, kind := k, iBefore := ib } =
      { ms := x, ints := IntState.init, cyc := cyc, kind := k, iBefore := ib } := by
  simp [Core.boundary, IntState.atBoundary, IntState.init, IntKind.isSeq]

theorem vf_init_brk : IntState.init.vectorFetch .brk = (0xFFFE, IntState.init) := by
  simp [IntState.vectorFetch, IntState.init, IntKind.hijackable, IntKind.vector, IntKind.vecIrq]

theorem complete_good (c : Core) (v : UInt8) (hg : Good c) :
    (c.complete Core.idle v).ms = c.ms.complete v ∧ Good (c.complete Core.idle v) := by
  obtain ⟨hints, hi, hv, hk⟩ := hg
  obtain ⟨hi', hv'⟩ := complete_latches c.ms v hi hv
  obtain ⟨ms, ints, cyc, kind, iB⟩ := c
  simp only at hints hi hv hk hi' hv'
  subst hints
  unfold Good Core.complete
  extract_lets ms0 start ms1 halted cyc' K iB'
  have hK : K = .none ∨ K = .brk := by
    simp only [K]
    split
    · split
      · exact hk
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
    · exact hk
  have hv1 : ms1.vec = 0xFFFE := hv'
  have hi1 : ms1.intPending = false := hi'
  have hrec : ∀ x : MicroState, x.vec = 0xFFFE → { x with vec := 0xFFFE } = x := by
    intro x h; cases x; simp_all
  rcases hK with hK | hK
  · simp only [hK, IntKind.isSeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sample_init,
      boundary_init]
    split <;> simp [hi1, hv1] <;> rfl
  · simp only [hK, IntKind.isSeq, Bool.true_and, vf_init_brk]
    split
    · simp only [sample_init, boundary_init, hrec ms1 hv1]
      split <;> simp [hi1, hv1] <;> rfl
    · simp only [sample_init, boundary_init]
      split <;> simp [hi1, hv1] <;> rfl

theorem runCycles_good (k : Nat) (c : Core) (m : Mem) (hg : Good c) :
    ((Core.runCycles k c Core.idle m).1.ms, (Core.runCycles k c Core.idle m).2) =
      iter k c.ms m := by
  induction k generalizing c m with
  | zero => rfl
  | succ k ih =>
    simp only [Core.runCycles, iter]
    unfold Core.cycle MicroState.cycle Core.busOp
    split
    · rename_i a h
      rw [h]
      obtain ⟨h1, h2⟩ := complete_good c (m.read a) hg
      rw [ih _ _ h2, h1]
    · rename_i a w h
      rw [h]
      obtain ⟨h1, h2⟩ := complete_good c w hg
      rw [ih _ _ h2, h1]

end Nes.Cpu.Proofs.Refinement.CoreRuns

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState

/-- From the boundary of a running processor, on flat memory with the interrupt lines idle,
the clocked core run for `microStep`'s cycle count ends at a boundary with `microStep`'s
registers and memory. -/
theorem core_runs_microStep (s : State) (m : Mem) (h : s.halted = false) :
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).1.ms.pos = 0 ∧
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).1.ms.cpu =
      (microStep s m).1 ∧
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).2 = (microStep s m).2.1 := by
  have hm : microStep s m = ((runInstr maxCycles (ofState s) m).1.cpu,
      (runInstr maxCycles (ofState s) m).2.1, (runInstr maxCycles (ofState s) m).2.2) := rfl
  have hg : CoreRuns.Good (Core.ofState s) := ⟨rfl, rfl, rfl, Or.inl rfl⟩
  have e := CoreRuns.runCycles_good (runInstr maxCycles (ofState s) m).2.2 (Core.ofState s) m hg
  have e2 := CoreRuns.runInstr_iter maxCycles (ofState s) m
  have hc : (Core.ofState s).ms = ofState s := rfl
  rw [hc, e2] at e
  simp only [Prod.mk.injEq] at e
  rw [hm]
  exact ⟨by rw [e.1]; exact CoreRuns.microStep_ends s m h, by rw [e.1], e.2⟩

end Nes.Cpu.Proofs.Refinement
