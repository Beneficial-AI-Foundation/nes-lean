import CODE.Nes.Apu.Pulse
import CODE.Nes.Apu.Noise

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Apu.Units`. -/

namespace Nes.Apu.Proofs
open Nes.Apu
/-- The NESdev "APU Length Counter" table, as documented. -/
def lengthTableDoc : List UInt8 :=
  [10, 254, 20, 2, 40, 4, 80, 6, 160, 8, 60, 10, 14, 12, 26, 14,
   12, 16, 24, 18, 48, 20, 96, 22, 192, 24, 72, 26, 16, 28, 32, 30]
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- First return of the long-mode LFSR to 1 within `fuel` steps: `k` such that
`lfsrStep^[k] 1 = 1`, or `0` if none. -/
def lfsrFirstReturn : Nat → Nat → UInt16 → Nat
  | 0, _, _ => 0
  | fuel + 1, k, x =>
    let y := lfsrStep false x
    if y == 1 then k + 1 else lfsrFirstReturn fuel (k + 1) y
end Nes.Apu.Proofs
