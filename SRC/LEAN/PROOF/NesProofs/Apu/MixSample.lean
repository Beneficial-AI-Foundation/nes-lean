import CODE.Nes.Apu.Apu
import PROOF.NesProofs.Apu.Mixer

/-!
# The runtime mixer `Nes.Apu.mixSample` and its wiring into `Apu.sample`

Bridges from the fixed-point mixer the emulator runs to the tables of `CODE.Nes.Apu.Mixer`
(REVIEW_PLAN.md, decision D5: shared bridges, stated as SECONDARY specs before a primary uses
them):

* `mixSample_runtime_tables`: the two `UInt16` tables hold exactly `pulseLevels` and `tndLevels`;
* `mixSample_formula`: for any five `UInt8` inputs, `mixSample` is the sum of the two table
  entries selected by the masked inputs, capped at 65535 (it saturates, never wraps);
* `mixSample_wiring`: `Apu.sample` is `mixSample` of the five channel outputs.

Helpers are `private` (parallel proof files share the namespace).
-/

namespace Nes.Apu.Proofs
open Nes.Apu

/-- The two runtime tables are the level lists, entry for entry. -/
theorem mixSample_runtime_tables :
    pulseTable.toList.map UInt16.toNat = pulseLevels ∧
      tndTable.toList.map UInt16.toNat = tndLevels :=
  ⟨pulseTable_levels, tndTable_levels⟩

/-- `tableAt` reads the table's list at the index, 0 out of range. -/
private theorem mixSample_tableAt_toNat (a : Array UInt16) (i : USize) :
    (tableAt a i).toNat = (a.toList.map UInt16.toNat).getD i.toNat 0 := by
  unfold tableAt
  split
  · rename_i h
    simp [List.getD, Array.uget, h]
  · rename_i h
    have h' : a.size ≤ i.toNat := by omega
    simp [List.getD, h']

private theorem mixSample_and15 (x : UInt8) : (x &&& 15).toNat ≤ 15 := by
  simp [UInt8.toNat_and]; exact Nat.and_le_right

private theorem mixSample_and127 (x : UInt8) : (x &&& 127).toNat ≤ 127 := by
  simp [UInt8.toNat_and]; exact Nat.and_le_right

/-- The saturating 32-bit sum of two 16-bit entries is `min 65535` of their sum. -/
private theorem mixSample_sat (A B : UInt16) :
    (if A.toUInt32 + B.toUInt32 > 65535 then (65535 : UInt16)
      else (A.toUInt32 + B.toUInt32).toUInt16).toNat = min 65535 (A.toNat + B.toNat) := by
  have := A.toNat_lt
  have := B.toNat_lt
  split
  · rename_i h
    simp [UInt32.lt_iff_toNat_lt] at h
    simp
    omega
  · rename_i h
    simp [UInt32.lt_iff_toNat_lt] at h
    simp
    omega

/-- The mixer the emulator runs saturates: for any inputs, it is the sum of the pulse entry at
`(p1 &&& 15) + (p2 &&& 15)` and the tnd entry at `3 (t &&& 15) + 2 (n &&& 15) + (d &&& 127)`,
capped at 65535. -/
theorem mixSample_formula : ∀ p1 p2 t n d : UInt8,
    (Nes.Apu.mixSample p1 p2 t n d).toNat = min 65535
      (Nes.Apu.pulseLevels.getD ((p1 &&& 15).toNat + (p2 &&& 15).toNat) 0 +
        Nes.Apu.tndLevels.getD
          (3 * (t &&& 15).toNat + 2 * (n &&& 15).toNat + (d &&& 127).toNat) 0) := by
  intro p1 p2 t n d
  have h1 := mixSample_and15 p1
  have h2 := mixSample_and15 p2
  have h3 := mixSample_and15 t
  have h4 := mixSample_and15 n
  have h5 := mixSample_and127 d
  have hi : ((p1 &&& 15) + (p2 &&& 15)).toUSize.toNat =
      (p1 &&& 15).toNat + (p2 &&& 15).toNat := by
    simp only [UInt8.toNat_toUSize, UInt8.toNat_add]; omega
  have hk : (3 * (t &&& 15) + 2 * (n &&& 15) + (d &&& 127)).toUSize.toNat =
      3 * (t &&& 15).toNat + 2 * (n &&& 15).toNat + (d &&& 127).toNat := by
    simp only [UInt8.toNat_toUSize, UInt8.toNat_add, UInt8.toNat_mul,
      show (3 : UInt8).toNat = 3 from rfl, show (2 : UInt8).toNat = 2 from rfl]
    omega
  unfold mixSample
  dsimp only
  rw [mixSample_sat, mixSample_tableAt_toNat, mixSample_tableAt_toNat, hi, hk,
    pulseTable_levels, tndTable_levels]

/-- `Apu.sample` feeds the five channel outputs to `mixSample`. -/
theorem mixSample_wiring : ∀ a : Nes.Apu.Apu,
    a.sample =
      Nes.Apu.mixSample a.p1.output a.p2.output a.tri.output a.noise.output a.dmc.output :=
  fun _ => rfl

end Nes.Apu.Proofs
