import PROOF.NesProofs.Apu.Mixer
import PROOF.NesProofs.Apu.MixSample

/-!
# Order and accuracy of the runtime mixer `Nes.Apu.mixSample`

Two facts about the 16-bit mixer the emulator runs, for channel levels in their hardware ranges
(`0 … 15` for the tone, triangle and noise channels, `0 … 127` for the sample channel):

* `mixSample_monotone`: turning one channel up never lowers the output. Both level lists are
  non-decreasing (checked by kernel evaluation, entry against next entry), and the saturating
  sum of `mixSample_formula` is monotone in both entries.
* `mixSample_error`: the output, read as a fraction of 65535, is within `1/131070 + 13/1000` of
  the exact formula `mix`. It combines the two table error bounds (`T_APU_2_pulseTable_err`,
  `T_APU_2_tndTable_err`); where the sum saturates at 65535, the exact formula is at most 1
  (`T_APU_2_bounds`).

Helpers are `private` and prefixed `mso_` (parallel proof files share the namespace).
-/

namespace Nes.Apu.Proofs
open Nes.Apu

/-! ### Level lists are non-decreasing -/

/-- A function on `0 … N-1` that never decreases from one index to the next is monotone. -/
private theorem mso_mono_of_step (f : Nat → Nat) (N : Nat)
    (h : ∀ i, i + 1 < N → f i ≤ f (i + 1)) : ∀ i j, i ≤ j → j < N → f i ≤ f j := by
  intro i j hij hj
  induction j with
  | zero => rw [Nat.le_zero.mp hij]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · exact Nat.le_trans (ih (by omega) (by omega)) (h j hj)
    · rw [heq]; exact Nat.le_refl _

private theorem mso_pulse_step :
    ∀ i, i + 1 < 31 → pulseLevels.getD i 0 ≤ pulseLevels.getD (i + 1) 0 := by
  have h : ∀ i < 30, pulseLevels.getD i 0 ≤ pulseLevels.getD (i + 1) 0 := by decide +kernel
  intro i hi; exact h i (by omega)

private theorem mso_tnd_step :
    ∀ i, i + 1 < 203 → tndLevels.getD i 0 ≤ tndLevels.getD (i + 1) 0 := by
  have h : ∀ i < 202, tndLevels.getD i 0 ≤ tndLevels.getD (i + 1) 0 := by decide +kernel
  intro i hi; exact h i (by omega)

private theorem mso_pulse_mono {i j : Nat} (hij : i ≤ j) (hj : j < 31) :
    pulseLevels.getD i 0 ≤ pulseLevels.getD j 0 :=
  mso_mono_of_step (fun i => pulseLevels.getD i 0) 31 mso_pulse_step i j hij hj

private theorem mso_tnd_mono {i j : Nat} (hij : i ≤ j) (hj : j < 203) :
    tndLevels.getD i 0 ≤ tndLevels.getD j 0 :=
  mso_mono_of_step (fun i => tndLevels.getD i 0) 203 mso_tnd_step i j hij hj

/-! ### Masks -/

private theorem mso_and15_id : ∀ x : UInt8, x < 16 → x &&& 15 = x := by decide

private theorem mso_and127_id : ∀ x : UInt8, x < 128 → x &&& 127 = x := by decide

private theorem mso_and15_le (x : UInt8) : (x &&& 15).toNat ≤ 15 := by
  simp [UInt8.toNat_and]; exact Nat.and_le_right

private theorem mso_and127_le (x : UInt8) : (x &&& 127).toNat ≤ 127 := by
  simp [UInt8.toNat_and]; exact Nat.and_le_right

/-- Under its mask, a level at most a smaller-than-mask level stays at most it. -/
private theorem mso_mask15 {x y : UInt8} (h : x ≤ y) (hy : y < 16) :
    (x &&& 15).toNat ≤ (y &&& 15).toNat ∧ (y &&& 15).toNat < 16 := by
  have hx : x < 16 := UInt8.lt_of_le_of_lt h hy
  rw [mso_and15_id x hx, mso_and15_id y hy]
  exact ⟨UInt8.le_iff_toNat_le.mp h, UInt8.lt_iff_toNat_lt.mp hy⟩

private theorem mso_mask127 {x y : UInt8} (h : x ≤ y) (hy : y < 128) :
    (x &&& 127).toNat ≤ (y &&& 127).toNat ∧ (y &&& 127).toNat < 128 := by
  have hx : x < 128 := UInt8.lt_of_le_of_lt h hy
  rw [mso_and127_id x hx, mso_and127_id y hy]
  exact ⟨UInt8.le_iff_toNat_le.mp h, UInt8.lt_iff_toNat_lt.mp hy⟩

/-- The saturating sum is monotone in both entries. -/
private theorem mso_sat_mono {A A' B B' : Nat} (hA : A ≤ A') (hB : B ≤ B') :
    min 65535 (A + B) ≤ min 65535 (A' + B') := by omega

/-! ### Monotonicity -/

/-- Turning any one channel up, within its hardware range, never lowers the mixer output. -/
theorem mixSample_monotone :
    (∀ p1 p1' p2 t n d : UInt8, p1 ≤ p1' → p1' < 16 →
      mixSample p1 p2 t n d ≤ mixSample p1' p2 t n d) ∧
    (∀ p1 p2 p2' t n d : UInt8, p2 ≤ p2' → p2' < 16 →
      mixSample p1 p2 t n d ≤ mixSample p1 p2' t n d) ∧
    (∀ p1 p2 t t' n d : UInt8, t ≤ t' → t' < 16 →
      mixSample p1 p2 t n d ≤ mixSample p1 p2 t' n d) ∧
    (∀ p1 p2 t n n' d : UInt8, n ≤ n' → n' < 16 →
      mixSample p1 p2 t n d ≤ mixSample p1 p2 t n' d) ∧
    (∀ p1 p2 t n d d' : UInt8, d ≤ d' → d' < 128 →
      mixSample p1 p2 t n d ≤ mixSample p1 p2 t n d') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p1 p1' p2 t n d h h'
    rw [UInt16.le_iff_toNat_le, mixSample_formula, mixSample_formula]
    have hm := mso_mask15 h h'
    have := mso_and15_le p2
    exact mso_sat_mono (mso_pulse_mono (by omega) (by omega)) (Nat.le_refl _)
  · intro p1 p2 p2' t n d h h'
    rw [UInt16.le_iff_toNat_le, mixSample_formula, mixSample_formula]
    have hm := mso_mask15 h h'
    have := mso_and15_le p1
    exact mso_sat_mono (mso_pulse_mono (by omega) (by omega)) (Nat.le_refl _)
  · intro p1 p2 t t' n d h h'
    rw [UInt16.le_iff_toNat_le, mixSample_formula, mixSample_formula]
    have hm := mso_mask15 h h'
    have := mso_and15_le n
    have := mso_and127_le d
    exact mso_sat_mono (Nat.le_refl _) (mso_tnd_mono (by omega) (by omega))
  · intro p1 p2 t n n' d h h'
    rw [UInt16.le_iff_toNat_le, mixSample_formula, mixSample_formula]
    have hm := mso_mask15 h h'
    have := mso_and15_le t
    have := mso_and127_le d
    exact mso_sat_mono (Nat.le_refl _) (mso_tnd_mono (by omega) (by omega))
  · intro p1 p2 t n d d' h h'
    rw [UInt16.le_iff_toNat_le, mixSample_formula, mixSample_formula]
    have hm := mso_mask127 h h'
    have := mso_and15_le t
    have := mso_and15_le n
    exact mso_sat_mono (Nat.le_refl _) (mso_tnd_mono (by omega) (by omega))

/-! ### Error against the exact formula -/

private theorem mso_frac_add (a b : Nat) :
    frac (a + b) 65535 = frac a 65535 + frac b 65535 := by
  unfold frac
  rw [Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

/-- For in-range levels, the mixer output read as a fraction of 65535 is within
`1/131070 + 13/1000` of the exact mixing formula, in both directions. -/
theorem mixSample_error : ∀ p1 p2 t n d : UInt8, p1 < 16 → p2 < 16 → t < 16 → n < 16 →
    d < 128 →
    mix p1.toNat p2.toNat t.toNat n.toNat d.toNat ≤
      frac (mixSample p1 p2 t n d).toNat 65535 + frac 1 131070 + frac 13 1000 ∧
    frac (mixSample p1 p2 t n d).toNat 65535 ≤
      mix p1.toNat p2.toNat t.toNat n.toNat d.toNat + frac 1 131070 + frac 13 1000 := by
  intro p1 p2 t n d h1 h2 ht hn hd
  have hf := mixSample_formula p1 p2 t n d
  rw [mso_and15_id p1 h1, mso_and15_id p2 h2, mso_and15_id t ht, mso_and15_id n hn,
    mso_and127_id d hd] at hf
  have h1' := UInt8.lt_iff_toNat_lt.mp h1
  have h2' := UInt8.lt_iff_toNat_lt.mp h2
  have ht' := UInt8.lt_iff_toNat_lt.mp ht
  have hn' := UInt8.lt_iff_toNat_lt.mp hn
  have hd' := UInt8.lt_iff_toNat_lt.mp hd
  have pe := T_APU_2_pulseTable_err (p1.toNat + p2.toNat) (by simp at h1' h2'; omega)
  have te := T_APU_2_tndTable_err (t := t.toNat) (n := n.toNat) (d := d.toNat)
    (by simpa using ht') (by simpa using hn') (by simpa using hd')
  have hb := (T_APU_2_bounds (p1 := p1.toNat) (p2 := p2.toNat) (t := t.toNat) (n := n.toNat)
    (d := d.toNat) (by simp at h1'; omega) (by simp at h2'; omega) (by simp at ht'; omega)
    (by simp at hn'; omega) (by simp at hd'; omega)).2
  have hmix : mix p1.toNat p2.toNat t.toNat n.toNat d.toNat =
      pulseOut (p1.toNat + p2.toNat) + tndOut t.toNat n.toNat d.toNat := rfl
  rw [hf, hmix]
  rw [hmix] at hb
  generalize pulseLevels.getD (p1.toNat + p2.toNat) 0 = P at pe ⊢
  generalize tndLevels.getD (3 * t.toNat + 2 * n.toNat + d.toNat) 0 = T at te ⊢
  generalize pulseOut (p1.toNat + p2.toNat) = po at pe hb ⊢
  generalize tndOut t.toNat n.toNat d.toNat = to at te hb ⊢
  have e1 : (0 : Rat) ≤ frac 1 131070 := frac_zero_le (by decide)
  have e2 : (0 : Rat) ≤ frac 13 1000 := frac_zero_le (by decide)
  have hup : frac (min 65535 (P + T)) 65535 ≤ frac (P + T) 65535 :=
    frac_le (by decide) (by decide) (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
  rw [mso_frac_add] at hup
  constructor
  · by_cases hs : P + T ≤ 65535
    · rw [Nat.min_eq_right hs, mso_frac_add]
      grind
    · have h1r : frac (min 65535 (P + T)) 65535 = 1 := by
        rw [Nat.min_eq_left (by omega)]; decide +kernel
      rw [h1r]
      grind
  · grind

end Nes.Apu.Proofs
