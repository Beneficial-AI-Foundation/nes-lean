import SPEC.NesSpec.Model.Cpu.Refinement.Prefix

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.Refinement.Classes`. -/

namespace Nes.Cpu.Proofs.Refinement
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu MicroState
/-- **T-REF-1** (statement). -/
def T_REF_1_stmt : Prop :=
  ∀ (s : State) (m : Mem), s.halted = false → microStep s m = step s m
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu MicroState
/-- T-REF-1 restricted to the opcodes of one instruction class. -/
def ClassRefines (c : Cls) : Prop :=
  ∀ (s : State) (m : Mem), s.halted = false → classify (decode (m.read s.pc)) = c →
    microStep s m = step s m
end Nes.Cpu.Proofs.Refinement
