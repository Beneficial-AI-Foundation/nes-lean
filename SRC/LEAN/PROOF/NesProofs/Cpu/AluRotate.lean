import CODE.Nes.Cpu.Alu

/-!
# `Nes.Cpu.Proofs` — T-CPU-2 (rotates pinned exactly)

## Spec

For every byte `v` and carry `c`:

* **ROL.** `spec.rol v c` returns `(2·v + c) mod 256` and carries out the old bit 7
  (`T_CPU_2_rol`).
* **ROR.** `spec.ror v c` returns `⌊v / 2⌋ + 128·c` and carries out the old bit 0
  (`T_CPU_2_ror`).

These pin the two rotates exactly, where `T_CPU_2_ror_rol` and `T_CPU_2_rol_ror` only say
that they undo each other.

Method: 512 cases each (one byte and one flag), closed by kernel evaluation.
-/

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu

/-- ROL is `(2·v + c) mod 256`, carry = old bit 7. -/
theorem T_CPU_2_rol (v : UInt8) (c : Bool) :
    (spec.rol v c).r.toNat = (2 * v.toNat + c.toNat) % 256 ∧
    (spec.rol v c).c = v.toNat.testBit 7 := by
  revert v c; decide +kernel

/-- ROR is `⌊v / 2⌋ + 128·c`, carry = old bit 0. -/
theorem T_CPU_2_ror (v : UInt8) (c : Bool) :
    (spec.ror v c).r.toNat = v.toNat / 2 + 128 * c.toNat ∧
    (spec.ror v c).c = v.toNat.testBit 0 := by
  revert v c; decide +kernel

end Nes.Cpu.Proofs
