import PROOF.NesProofs.Cpu.Interrupts
import PROOF.NesProofs.Cpu.InterruptsHijack
import PROOF.NesProofs.Cpu.InterruptsHijackIrq
import PROOF.NesProofs.Cpu.InterruptsLatency
import PROOF.NesProofs.Cpu.InterruptsMasking
import PROOF.NesProofs.Cpu.NmiHeld
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.Specs.SecondaryInterrupts
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Interrupts

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem masked_interrupt_requests_never_taken : NesSpec.masked_interrupt_requests_never_taken := by
  unfold NesSpec.masked_interrupt_requests_never_taken
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_irq_masked,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_run,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_opcode,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_any,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_console,
    runFrame_steps⟩

theorem pending_nmi_takes_over_interrupt_vector : NesSpec.pending_nmi_takes_over_interrupt_vector := by
  unfold NesSpec.pending_nmi_takes_over_interrupt_vector
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_hijack_decision,
    T_CPU_7_hijack,
    T_CPU_7_hijack_mid,
    @Nes.Cpu.Proofs.T_CPU_7_hijack_late,
    @Nes.Cpu.Proofs.T_CPU_7_hijack_irq,
    T_CPU_7_brk,
    T_CPU_7_entry,
    @Nes.Cpu.Proofs.T_CPU_7_entry_irq⟩

theorem nmi_stays_pending_until_served : NesSpec.nmi_stays_pending_until_served := by
  unfold NesSpec.nmi_stays_pending_until_served
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_nmi_latch,
    @Nes.Cpu.Proofs.T_CPU_7_nmi_held,
    @Nes.Cpu.Proofs.T_CPU_7_nmi_held_console,
    T_CPU_7_nmi_latency_edge,
    @Nes.Cpu.Proofs.T_CPU_7_nmi_latency_edge_irq,
    runFrame_steps⟩

end NesProofs
