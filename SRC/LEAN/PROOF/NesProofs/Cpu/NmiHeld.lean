import PROOF.NesProofs.Cpu.Interrupts
import PROOF.NesProofs.System.Interrupts

/-!
# `Nes.Cpu.Proofs.NmiHeld` — T-CPU-7: a seen NMI edge stays pending until its vector is fetched

* `T_CPU_7_nmi_held`: one cycle of the clocked core, any lines and any bus byte: an NMI edge
  seen in the cycle, or one already pending in a cycle that is not the vector-fetch cycle
  (cycle 5) of an interrupt sequence, leaves the NMI pending.
* `T_CPU_7_nmi_held_run`: by induction, the same for `k` cycles under any line schedule and
  bus-data stream (`coreRun`), when none of them is such a vector-fetch cycle.
* `T_CPU_7_nmi_held_console`: the same over `k` console cycles, through the CPU projection
  `T_SYS_4_cpu_projection` (RESET line low, no sprite copy, no sample fetch).
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs

private theorem nmiHeld_boundary (c : Core) : c.boundary.ints.nmiPending = c.ints.nmiPending := by
  simp only [Core.boundary]; split <;> (try split) <;> rfl

/-- **T-CPU-7 (NMI held, one cycle).** One cycle of the clocked core, with any lines and any bus
byte: if the cycle sees an NMI edge (line low before, high now), or an NMI is already pending and
the cycle is not cycle 5 of an interrupt sequence (where the vector is fetched), the NMI is
pending after the cycle. -/
theorem T_CPU_7_nmi_held (c : Core) (l : IntLines) (v : UInt8)
    (h : (c.ints.nmiPrev = false ∧ l.nmi = true) ∨
      (c.ints.nmiPending = true ∧ ¬ (c.ms.pos ≠ 0 ∧ c.kind.isSeq = true ∧ c.cyc + 1 = 5))) :
    (c.complete l v).ints.nmiPending = true := by
  unfold Core.complete
  extract_lets ms0 start ms halted cyc kind iBefore
  by_cases hb : (kind.isSeq && cyc == 5) = true
  · have hedge : c.ints.nmiPrev = false ∧ l.nmi = true := by
      rcases h with h | ⟨_, hn⟩
      · exact h
      · exfalso; apply hn
        simp only [kind, cyc, start, ms0] at hb
        by_cases hp : c.ms.pos = 0
        · simp [hp] at hb
        · simp only [beq_iff_eq, hp, ↓reduceIte, Bool.and_eq_true] at hb
          exact ⟨hp, hb.1, hb.2⟩
    rw [ite_eq_left hb]
    generalize hvf : c.ints.vectorFetch kind = p
    obtain ⟨vec, st⟩ := p
    have hprev : st.nmiPrev = c.ints.nmiPrev := by
      simp only [IntState.vectorFetch] at hvf
      split at hvf <;> cases hvf <;> rfl
    dsimp only
    split <;> simp only [nmiHeld_boundary, sc_nmiPending, hprev, hedge.1, hedge.2] <;> simp
  · rw [ite_eq_right hb]
    dsimp only
    split <;> simp only [nmiHeld_boundary, sc_nmiPending] <;>
      rcases h with h | ⟨h, -⟩ <;> simp [h]

/-- **T-CPU-7 (NMI held, any line schedule).** Run `k` cycles of the core under any line
schedule and any bus-data stream, from a core with an NMI pending: if none of the first `k`
cycles is cycle 5 of an interrupt sequence, the NMI is still pending after them. -/
theorem T_CPU_7_nmi_held_run (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) (k : Nat)
    (hp : c.ints.nmiPending = true)
    (hv : ∀ j < k, ¬ ((coreRun ls vs c j).ms.pos ≠ 0 ∧ (coreRun ls vs c j).kind.isSeq = true ∧
      (coreRun ls vs c j).cyc + 1 = 5)) :
    (coreRun ls vs c k).ints.nmiPending = true := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    exact T_CPU_7_nmi_held (coreRun ls vs c k) (ls k) (vs k)
      (Or.inr ⟨ih (fun j hj => hv j (by omega)), hv k (by omega)⟩)

/-- **T-CPU-7 (NMI held, whole console).** With the RESET line low and no sprite copy or
sample fetch during the first `k` console cycles, a processor with an NMI pending still has it
pending after the `k` cycles, provided none of them is cycle 5 of an interrupt sequence (where
the vector is fetched). -/
theorem T_CPU_7_nmi_held_console (n : Nes.System.Nes) (k : Nat) (hrst : n.resetLine = false)
    (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false)
    (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false)
    (hp : n.cpu.ints.nmiPending = true)
    (hv : ∀ j < k, ¬ ((Nes.runCycles j n).cpu.ms.pos ≠ 0 ∧
      (Nes.runCycles j n).cpu.kind.isSeq = true ∧ (Nes.runCycles j n).cpu.cyc + 1 = 5)) :
    (Nes.runCycles k n).cpu.ints.nmiPending = true := by
  have hproj : ∀ j, j ≤ k → (Nes.runCycles j n).cpu = coreRun (sysLines n) (sysData n) n.cpu j :=
    fun j hj => T_SYS_4_cpu_projection n j hrst (fun i hi => hdma i (by omega))
      (fun i hi => hdmc i (by omega))
  rw [hproj k (Nat.le_refl k)]
  exact T_CPU_7_nmi_held_run (sysLines n) (sysData n) n.cpu k hp
    (fun j hj => by rw [← hproj j (by omega)]; exact hv j hj)

end Nes.Cpu.Proofs
