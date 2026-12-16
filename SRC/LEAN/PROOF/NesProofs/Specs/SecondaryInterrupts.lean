import PROOF.NesProofs.Cpu.Interrupts
import PROOF.NesProofs.Cpu.InterruptsHijack
import PROOF.NesProofs.Cpu.InterruptsLatency
import SPEC.NesSpec.SECONDARY_SPECS.Interrupts

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_CPU_7_B_only_pushed : NesSpec.T_CPU_7_B_only_pushed :=
  @Nes.Cpu.Proofs.T_CPU_7_B_only_pushed

theorem T_CPU_7_brk : NesSpec.T_CPU_7_brk :=
  @Nes.Cpu.Proofs.T_CPU_7_brk

theorem T_CPU_7_entry : NesSpec.T_CPU_7_entry :=
  @Nes.Cpu.Proofs.T_CPU_7_entry

theorem T_CPU_7_hijack : NesSpec.T_CPU_7_hijack :=
  @Nes.Cpu.Proofs.T_CPU_7_hijack

theorem T_CPU_7_hijack_mid : NesSpec.T_CPU_7_hijack_mid :=
  @Nes.Cpu.Proofs.T_CPU_7_hijack_mid

theorem T_CPU_7_irq_masked_core : NesSpec.T_CPU_7_irq_masked_core :=
  @Nes.Cpu.Proofs.T_CPU_7_irq_masked_core

theorem T_CPU_7_nmi_latency : NesSpec.T_CPU_7_nmi_latency :=
  @Nes.Cpu.Proofs.T_CPU_7_nmi_latency

theorem T_CPU_7_nmi_latency_edge : NesSpec.T_CPU_7_nmi_latency_edge :=
  @Nes.Cpu.Proofs.T_CPU_7_nmi_latency_edge

theorem T_CPU_7_nmi_latency_mid : NesSpec.T_CPU_7_nmi_latency_mid :=
  @Nes.Cpu.Proofs.T_CPU_7_nmi_latency_mid

theorem T_CPU_7_nmi_taken : NesSpec.T_CPU_7_nmi_taken :=
  @Nes.Cpu.Proofs.T_CPU_7_nmi_taken

theorem hj_quiet_run : NesSpec.hj_quiet_run :=
  @Nes.Cpu.Proofs.hj_quiet_run

theorem runSched_add : NesSpec.runSched_add :=
  @Nes.Cpu.Proofs.runSched_add

theorem runSched_const : NesSpec.runSched_const :=
  @Nes.Cpu.Proofs.runSched_const

end NesProofs
