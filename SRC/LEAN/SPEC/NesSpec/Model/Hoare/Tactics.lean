import SPEC.NesSpec.Model.Hoare.Rules

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Hoare.Tactics`. -/

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- The code bytes of the example at `$8000`. -/
def exCode : List UInt8 := [0xA9, 0x05, 0x85, 0x10]
end Nes.Hoare
