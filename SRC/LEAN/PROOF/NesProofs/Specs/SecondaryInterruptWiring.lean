import PROOF.NesProofs.System.Interrupts
import SPEC.NesSpec.SECONDARY_SPECS.InterruptWiring

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_SYS_4_cpu_projection : NesSpec.T_SYS_4_cpu_projection :=
  @Nes.System.Proofs.T_SYS_4_cpu_projection

theorem T_SYS_4_cpu_projection_mem : NesSpec.T_SYS_4_cpu_projection_mem :=
  @Nes.System.Proofs.T_SYS_4_cpu_projection_mem

theorem T_SYS_4_step_cpu : NesSpec.T_SYS_4_step_cpu :=
  @Nes.System.Proofs.T_SYS_4_step_cpu

end NesProofs
