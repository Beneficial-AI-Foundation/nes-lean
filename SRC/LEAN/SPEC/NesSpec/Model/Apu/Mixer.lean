import CODE.Nes.Apu.Mixer

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Apu.Mixer`. -/

namespace Nes.Apu.Proofs
open Nes.Apu
/-- Round half up: `⌊a / b + 1/2⌋`. -/
def roundFrac (a b : Nat) : Nat := (2 * a + b) / (2 * b)
end Nes.Apu.Proofs
