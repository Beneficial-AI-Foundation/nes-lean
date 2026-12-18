import SPEC.NesSpec.Model.Hoare.Tactics

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Hoare.Examples.Homebrew`
(where the routine, its source and its licence are described). -/

namespace Nes.Hoare.Examples
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.Hoare
/-- The tail's classification of the counter's high byte. -/
def hb_classify (y : UInt8) : UInt8 := if y - 10 < 3 then y - 10 else 3

/-- `getTVSystem` (paldetect.s, © 2011 Damian Yerrick, all-permissive), assembled at `$C5A0`
with `nmis = $13`; byte-identical to `spritecans.nes` at file offset `$5B0`. -/
def hb_code : List UInt8 :=
  [0xA2, 0x00, 0xA0, 0x00, 0xA5, 0x13, 0xC5, 0x13, 0xF0, 0xFC, 0xA5, 0x13,
   0xE8, 0xD0, 0x01, 0xC8, 0xC5, 0x13, 0xF0, 0xF8,
   0x98, 0x38, 0xE9, 0x0A, 0xC9, 0x03, 0x90, 0x02, 0xA9, 0x03, 0x60]

/-- Running CPU with the routine in memory. -/
def hb_inv (s : State) (m : Mem) : Prop := s.halted = false ∧ codeAt m 0xC5A0 hb_code

/-- The 16-bit iteration counter `Y:X`. -/
def hb_cnt (s : State) : Nat := s.y.toNat * 256 + s.x.toNat

/-- The routine, run on the processor model from its own bytes at `$C5A0`, ends a measurement
of `cnt` loop iterations with result `r`: entered at its counting loop `nmiwait2` (`$C5AC`) with
the counter `Y:X` one below `cnt` and the NMI already counted (`nmis`, zero-page `$13`, differs
from `A`), it reaches the `rts` at `$C5BE` with `A = r`, the counter equal to `cnt`, and its
bytes still in memory. -/
def hb_region (cnt : Nat) (r : UInt8) : Prop :=
  Triple (fun s m => hb_inv s m ∧ s.a ≠ m.read 0x13 ∧ hb_cnt s = cnt - 1) 0xC5AC 0xC5BE
    (fun s m => hb_inv s m ∧ s.a = r ∧ hb_cnt s = cnt)
end Nes.Hoare.Examples
