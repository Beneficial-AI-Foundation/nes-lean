import CODE.Nes.Cpu.Alu
import PROOF.NesProofs.Cpu.Alu

/-!
# `Nes.Cpu.Proofs.AluStd` — the fast ADC, SBC and Z/N update, on the standard axioms

The same facts as `T_REF_2_adc`, `T_REF_2_sbc` and `T_REF_2_nz` in `PROOF.NesProofs.Cpu.Alu`,
proved here without any SAT-based tactic, so that only `propext`, `Classical.choice` and
`Quot.sound` are used:

* `adc`: `fast.adc a m c = spec.adc a m c` for every `a m : UInt8`, `c : Bool`. Exhaustive
  kernel evaluation, one theorem per carry-in (65536 cases each, about 50 s each).
* `sbc`: `fast.sbc a m c = spec.sbc a m c`. `fast.sbc` is ADC of the complement by definition,
  and `spec.sbc a m c = spec.adc a (~~~m) c` is `T_CPU_1_sbc_eq_adc_compl` (standard axioms).
* `nz`: `Flags.ofByte (fast.nz p r) = spec.nz (Flags.ofByte p) r`. The byte `r` enters
  `fast.nz` only through two bits (zero test, bit 7), so the claim reduces to a 1024-case
  `decide` over `p` and two booleans.
* `setZN_eq_nz`: `(s.setZN r).p = fast.nz s.p r`, by definition.
-/

namespace Nes.Cpu.Proofs.AluStd

open Nes.Cpu Nes.Cpu.Alu

/-- ADC with carry-in clear: exhaustive over both operands. -/
theorem adc_false : ∀ (a m : UInt8), fast.adc a m false = spec.adc a m false := by
  decide +kernel

/-- ADC with carry-in set: exhaustive over both operands. -/
theorem adc_true : ∀ (a m : UInt8), fast.adc a m true = spec.adc a m true := by
  decide +kernel

theorem adc (a m : UInt8) (c : Bool) : fast.adc a m c = spec.adc a m c := by
  cases c
  · exact adc_false a m
  · exact adc_true a m

theorem sbc (a m : UInt8) (c : Bool) : fast.sbc a m c = spec.sbc a m c := by
  rw [(T_CPU_1_sbc_eq_adc_compl a m c).1]
  exact adc a (~~~m) c

private theorem aluStd_ofByte_nz : ∀ (p : UInt8) (z n : Bool),
    Flags.ofByte ((p &&& 0x7D) ||| (if z then 0x02 else 0) ||| (if n then 0x80 else 0)) =
      { Flags.ofByte p with z := z, n := n } := by
  decide

theorem nz (p r : UInt8) : Flags.ofByte (fast.nz p r) = spec.nz (Flags.ofByte p) r := by
  have hz : (if r == 0 then (0x02 : UInt8) else 0) = if decide (r.toNat = 0) then 0x02 else 0 := by
    revert r; decide
  have hn : r &&& 0x80 = if decide (128 ≤ r.toNat) then 0x80 else 0 := by
    revert r; decide
  rw [fast.nz, hz, hn, aluStd_ofByte_nz]
  rfl

theorem setZN_eq_nz (s : State) (r : UInt8) : (s.setZN r).p = fast.nz s.p r := rfl

/-- The four facts of `NesSpec.fast_add_subtract_matches_reference`, in its order. -/
theorem fast_add_subtract :
    (∀ (a m : UInt8) (c : Bool), fast.adc a m c = spec.adc a m c) ∧
    (∀ (a m : UInt8) (c : Bool), fast.sbc a m c = spec.sbc a m c) ∧
    (∀ (p r : UInt8), Flags.ofByte (fast.nz p r) = spec.nz (Flags.ofByte p) r) ∧
    (∀ (s : State) (r : UInt8), (s.setZN r).p = fast.nz s.p r) :=
  ⟨adc, sbc, nz, setZN_eq_nz⟩

end Nes.Cpu.Proofs.AluStd
