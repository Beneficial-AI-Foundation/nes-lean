import PROOF.NesProofs.Cpu.Isa
import SPEC.NesSpec.SECONDARY_SPECS.MemoryAddressing

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem T_CPU_5_pageCross : NesSpec.T_CPU_5_pageCross :=
  @Nes.Cpu.Proofs.T_CPU_5_pageCross

end NesProofs
