import PROOF.NesProofs.Cpu.Interrupts
import PROOF.NesProofs.Cpu.InterruptsHijack
import PROOF.NesProofs.Cpu.InterruptsLatency
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Interrupts

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem interrupt_masking : NesSpec.interrupt_masking := by
  unfold NesSpec.interrupt_masking
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_irq_masked,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_run,
    @Nes.Cpu.Proofs.T_CPU_7_irq_masked_opcode⟩

theorem nmi_hijack : NesSpec.nmi_hijack := by
  unfold NesSpec.nmi_hijack
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_hijack_decision,
    @Nes.Cpu.Proofs.T_CPU_7_hijack_late,
    @Nes.Cpu.Proofs.T_CPU_7_entry_irq⟩

theorem nmi_latency : NesSpec.nmi_latency := by
  unfold NesSpec.nmi_latency
  exact ⟨@Nes.Cpu.Proofs.T_CPU_7_nmi_latch,
    @Nes.Cpu.Proofs.T_CPU_7_nmi_latency_edge_irq⟩

end NesProofs
