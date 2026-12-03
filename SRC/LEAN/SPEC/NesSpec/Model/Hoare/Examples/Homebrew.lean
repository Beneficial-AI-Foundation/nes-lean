import SPEC.NesSpec.Model.Hoare.Tactics

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Hoare.Examples.Homebrew`. -/

namespace Nes.Hoare.Examples
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.Hoare
/-- The tail's classification of the counter's high byte. -/
def hb_classify (y : UInt8) : UInt8 := if y - 10 < 3 then y - 10 else 3
end Nes.Hoare.Examples
