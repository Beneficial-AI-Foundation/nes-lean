import PROOF.NesProofs.System.Dma

/-! # The sprite-memory copy leaves the sample channel idle and work memory unchanged

`T_SYS_2_oam_dma` (in `PROOF.NesProofs.System.Dma`) states the pause, the copy and the clocks.
This file adds what the console looks like when the pause ends: the DMC DMA unit is still idle
with no sample playing (`DmcIdle`), and work memory is what it was after the `$4014` write.
-/

namespace Nes.System.Proofs.DmaPause

open Nes.System Nes.Ppu Nes.Bus Nes.System.Proofs

/-- `dma_run` with `DmcIdle` carried along: while the DMA unit runs, every cycle keeps the DMC
DMA unit idle, leaves work memory alone and does not clock the CPU core. -/
private theorem dmaPause_run (j : Nat) (n1 : Nes) (src : UInt16 → UInt8)
    (hrst : n1.resetLine = false)
    (hsrc : ∀ a, a < 0x2000 → src a = (n1.cpuRead a).2) (hp : n1.dma.page < 0x20)
    (hact : ∀ i < j, (DmaView.run src i (view n1)).dma.active = true) (hdmc : DmcIdle n1) :
    view (Nes.runCycles j n1) = DmaView.run src j (view n1) ∧
      (Nes.runCycles j n1).ram = n1.ram ∧ DmcIdle (Nes.runCycles j n1) := by
  induction j generalizing n1 with
  | zero => exact ⟨rfl, rfl, hdmc⟩
  | succ j ih =>
    have s := stepCycle_dma n1 src hrst (hact 0 (by omega)) hdmc hp hsrc
    have hpage : (Nes.stepCycle n1).dma.page = n1.dma.page := by
      have := congrArg (fun x => x.dma.page) s.1
      simp only [view] at this; rw [this]; exact (step_dma src _).2
    have r := ih (Nes.stepCycle n1) (by rw [stepCycle_resetLine]; exact hrst)
      (fun a h => (hsrc a h).trans (cpuRead_ram_eq _ _ a h s.2.1).symm)
      (by rw [hpage]; exact hp)
      (fun i hi => by rw [s.1]; exact hact (i + 1) (by omega)) s.2.2.2
    rw [runCycles_succ, r.1, r.2.1, s.1, s.2.1]
    exact ⟨rfl, rfl, r.2.2⟩

/-- **The end of the sprite-memory copy.** Under the hypotheses of `T_SYS_2_oam_dma`, after the
`$4014` write cycle and the 513 (514 on an odd write cycle) cycles of the copy, the DMC DMA unit
is idle with no sample playing (`DmcIdle`) and work memory is unchanged from the write cycle. -/
theorem oam_dma_dmc_idle_ram (n : Nes) (p : UInt8) (hp : p < 0x20)
    (hrst : n.resetLine = false) (hop : n.cpu.busOp = .write 0x4014 p)
    (hidle : n.dma.active = false) (hdmc : DmcIdle n) :
    DmcIdle (Nes.runCycles (if n.clock.cpuOdd then 514 else 513) (Nes.stepCycle n)) ∧
      (Nes.runCycles (if n.clock.cpuOdd then 514 else 513) (Nes.stepCycle n)).ram =
        (Nes.stepCycle n).ram := by
  have hw := write4014 n p hrst hop hidle hdmc
  have hd : (Nes.stepCycle n).dma = n.dma.start p n.clock.cpuOdd := hw.1
  have hrst1 : (Nes.stepCycle n).resetLine = false := by rw [stepCycle_resetLine]; exact hrst
  have hview : view (Nes.stepCycle n) =
      ⟨n.dma.start p n.clock.cpuOdd, (Nes.stepCycle n).ppu.oam, (Nes.stepCycle n).ppu.oamAddr⟩ := by
    unfold view; rw [hd]
  have mach := T_SYS_2_machine (fun a => ((Nes.stepCycle n).cpuRead a).2) n.dma p n.clock.cpuOdd
    (Nes.stepCycle n).ppu.oam (Nes.stepCycle n).ppu.oamAddr
  dsimp only at mach
  rw [← hview] at mach
  have hpage : (Nes.stepCycle n).dma.page < 0x20 := by rw [hd]; exact hp
  have fin := dmaPause_run (if n.clock.cpuOdd then 514 else 513) (Nes.stepCycle n)
    (fun a => ((Nes.stepCycle n).cpuRead a).2) hrst1 (fun _ _ => rfl) hpage
    (fun i hi => mach.1 i hi) hw.2
  exact ⟨fin.2.2, fin.2.1⟩

end Nes.System.Proofs.DmaPause
