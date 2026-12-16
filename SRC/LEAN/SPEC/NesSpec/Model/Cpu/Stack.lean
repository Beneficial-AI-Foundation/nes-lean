import CODE.Nes.Cpu.Isa

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.Stack`. -/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- Address of the stack cell for stack pointer `sp`. -/
@[inline] def stackAddr (sp : UInt8) : UInt16 := 0x100 ||| sp.toUInt16
end Nes.Cpu.Proofs
