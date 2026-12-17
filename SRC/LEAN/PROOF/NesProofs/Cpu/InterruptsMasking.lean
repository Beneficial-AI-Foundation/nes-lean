import PROOF.NesProofs.Cpu.Interrupts
import PROOF.NesProofs.System.Interrupts

/-!
# `Nes.Cpu.Proofs.InterruptsMasking` — T-CPU-7: IRQ masked under any line schedule

* `T_CPU_7_irq_masked_any`: the core layer of `T_CPU_7_irq_masked_run` for an arbitrary
  line schedule and bus-data stream (`coreRun`), not only constant lines and flat memory.
* `T_CPU_7_irq_masked_console`: the same inside the whole console, through the CPU
  projection `T_SYS_4_cpu_projection` (RESET line low, no sprite copy, no sample fetch).
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs

/-- The invariant of a masked run: latch clear, `iBefore` set, no IRQ sequence. -/
private theorem irqMaskedAny_inv (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) (k : Nat)
    (hp : c.ints.pollIrq = false) (hIb : c.iBefore = true) (hk : c.kind ≠ .irq)
    (hI : ∀ j ≤ k, (coreRun ls vs c j).ms.cpu.i = true) :
    (coreRun ls vs c k).ints.pollIrq = false ∧ (coreRun ls vs c k).iBefore = true ∧
      (coreRun ls vs c k).kind ≠ .irq := by
  induction k with
  | zero => exact ⟨hp, hIb, hk⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hI j (by omega))
    have hI0 := hI k (by omega)
    have hI1 := hI (k + 1) (by omega)
    have hc : coreRun ls vs c (k + 1) = (coreRun ls vs c k).complete (ls k) (vs k) := rfl
    rw [hc, complete_cpu] at hI1
    have h := T_CPU_7_irq_masked_core (coreRun ls vs c k) (ls k) (vs k) h1 hI0 h2 hI1 h3
    simp only at h
    obtain ⟨g1, -, g3, g4⟩ := h
    rw [hc]
    exact ⟨g1, g3, g4⟩

/-- **T-CPU-7 (IRQ masked, any line schedule).** Run `k` cycles of the core under any line
schedule and any bus-data stream, from a core whose IRQ poll latch is clear, with I set at the
start and after every cycle, and no IRQ sequence running: the IRQ poll latch stays clear and no
IRQ sequence is ever started. -/
theorem T_CPU_7_irq_masked_any (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) (k : Nat)
    (hp : c.ints.pollIrq = false) (hIb : c.iBefore = true) (hk : c.kind ≠ .irq)
    (hI : ∀ j ≤ k, (coreRun ls vs c j).ms.cpu.i = true) :
    (coreRun ls vs c k).ints.pollIrq = false ∧ (coreRun ls vs c k).kind ≠ .irq :=
  let h := irqMaskedAny_inv ls vs c k hp hIb hk hI
  ⟨h.1, h.2.2⟩

/-- **T-CPU-7 (IRQ masked, whole console).** With the RESET line low and no sprite copy or
sample fetch during the first `k` console cycles, a processor whose IRQ poll latch is clear,
with I set at the start and after every cycle, and no IRQ sequence running, still has the latch
clear and no IRQ sequence after the `k` cycles, whatever the console drives on the lines. -/
theorem T_CPU_7_irq_masked_console (n : Nes.System.Nes) (k : Nat) (hrst : n.resetLine = false)
    (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false)
    (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false)
    (hp : n.cpu.ints.pollIrq = false) (hIb : n.cpu.iBefore = true) (hk : n.cpu.kind ≠ .irq)
    (hI : ∀ j ≤ k, (Nes.runCycles j n).cpu.ms.cpu.i = true) :
    (Nes.runCycles k n).cpu.ints.pollIrq = false ∧ (Nes.runCycles k n).cpu.kind ≠ .irq := by
  have hproj : ∀ j, j ≤ k → (Nes.runCycles j n).cpu = coreRun (sysLines n) (sysData n) n.cpu j :=
    fun j hj => T_SYS_4_cpu_projection n j hrst (fun i hi => hdma i (by omega))
      (fun i hi => hdmc i (by omega))
  rw [hproj k (Nat.le_refl k)]
  exact T_CPU_7_irq_masked_any (sysLines n) (sysData n) n.cpu k hp hIb hk
    (fun j hj => by rw [← hproj j hj]; exact hI j hj)

end Nes.Cpu.Proofs
