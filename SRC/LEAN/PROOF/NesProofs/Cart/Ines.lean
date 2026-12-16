import CODE.Nes.Cart.Ines

/-!
# T-CART-1 — iNES header round trip

## Spec

* `decode_encode`: decoding the bytes `Header.toBytes h` produces (bytes 4–15) gives back
  `h`, for every well-formed `h`.
* `parse_serialize` (T-CART-1): `Header.WF h → parse (serialize h) = some h`. `WF` says each
  field fits its bit field, NES 2.0-only fields are zero in an iNES 1.0 header, and the
  mirroring is `horizontal`, `vertical` or `fourScreen`.
* `parse_of_short`: input shorter than 16 bytes is rejected.
* `parse_of_bad_magic` (T-CART-1): if the first four bytes are not `"NES"` `$1A`, `parse`
  returns `none`.
* `serialize_size`: the encoding is 16 bytes.

The proofs check byte-level facts exhaustively with `decide +kernel` (all 4096 twelve-bit
`UInt16` values, or all pairs of bytes) and use only the three standard axioms. The
`ines_*` lemmas state those facts one field at a time.
-/

namespace Nes.Cart

private def ines_chk16 (x : UInt16) : Bool :=
  (x.toUInt8.toUInt16 ||| (((x >>> 8) &&& 0xF).toUInt8.toUInt16 <<< 8) == x) &&
  ((x &&& 0xF).toUInt8.toUInt16 ||| (((x >>> 4) &&& 0xF).toUInt8.toUInt16 <<< 4)
      ||| (((x >>> 8) &&& 0xF).toUInt8.toUInt16 <<< 8) == x) &&
  decide ((x &&& 0xF).toUInt8 < 16) && decide (((x >>> 4) &&& 0xF).toUInt8 < 16) &&
  decide (((x >>> 8) &&& 0xF).toUInt8 < 16) &&
  (!decide (x < 256) || (x.toUInt8.toUInt16 == x &&
    ((x &&& 0xF).toUInt8.toUInt16 ||| (((x >>> 4) &&& 0xF).toUInt8.toUInt16 <<< 4) == x)))

private theorem ines_chk16_all : (List.range 4096).all (fun n => ines_chk16 n.toUInt16) = true := by
  decide +kernel

private theorem ines_chk16_of_lt {x : UInt16} (hx : x < 4096) : ines_chk16 x = true := by
  have hn : x.toNat < 4096 := hx
  have := List.all_eq_true.mp ines_chk16_all x.toNat (List.mem_range.mpr hn)
  have e : x.toNat.toUInt16 = x := UInt16.ofNat_toNat
  rwa [e] at this

/-- A 12-bit `UInt16` is its low byte plus its bits 8–11 shifted back into place. -/
theorem ines_join_byte_nibble {x : UInt16} (hx : x < 4096) :
    x.toUInt8.toUInt16 ||| (((x >>> 8) &&& 0xF).toUInt8.toUInt16 <<< 8) = x := by
  have := ines_chk16_of_lt hx; simp only [ines_chk16, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1

/-- A 12-bit `UInt16` is its three nibbles shifted back into place. -/
theorem ines_join_nibbles {x : UInt16} (hx : x < 4096) :
    (x &&& 0xF).toUInt8.toUInt16 ||| (((x >>> 4) &&& 0xF).toUInt8.toUInt16 <<< 4)
      ||| (((x >>> 8) &&& 0xF).toUInt8.toUInt16 <<< 8) = x := by
  have := ines_chk16_of_lt hx; simp only [ines_chk16, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.2

theorem ines_nibble0_lt {x : UInt16} (hx : x < 4096) : (x &&& 0xF).toUInt8 < 16 := by
  have := ines_chk16_of_lt hx
  simp only [ines_chk16, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.2

theorem ines_nibble1_lt {x : UInt16} (hx : x < 4096) : ((x >>> 4) &&& 0xF).toUInt8 < 16 := by
  have := ines_chk16_of_lt hx
  simp only [ines_chk16, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.2

theorem ines_nibble2_lt {x : UInt16} (hx : x < 4096) : ((x >>> 8) &&& 0xF).toUInt8 < 16 := by
  have := ines_chk16_of_lt hx
  simp only [ines_chk16, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

/-- An 8-bit `UInt16` survives the round trip through `UInt8`. -/
theorem ines_toUInt8_toUInt16 {x : UInt16} (hx : x < 256) : x.toUInt8.toUInt16 = x := by
  have := ines_chk16_of_lt (x := x) (by
    have : x.toNat < 256 := hx; show x.toNat < 4096; omega)
  simp only [ines_chk16, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at this
  exact (this.2.resolve_left (· hx)).1

/-- An 8-bit `UInt16` is its two nibbles shifted back into place. -/
theorem ines_join_nibbles8 {x : UInt16} (hx : x < 256) :
    (x &&& 0xF).toUInt8.toUInt16 ||| (((x >>> 4) &&& 0xF).toUInt8.toUInt16 <<< 4) = x := by
  have := ines_chk16_of_lt (x := x) (by
    have : x.toNat < 256 := hx; show x.toNat < 4096; omega)
  simp only [ines_chk16, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at this
  exact (this.2.resolve_left (· hx)).2

/-- A byte packed from two nibbles: the low and high nibbles read back. -/
theorem ines_pack_nibbles : ∀ lo hi : UInt8, lo < 16 → hi < 16 →
    (lo ||| (hi <<< 4)) &&& 0xF = lo ∧ (lo ||| (hi <<< 4)) >>> 4 = hi := by
  decide +kernel

/-- Byte 6 read back: mapper low nibble and the four flag bits. -/
theorem ines_byte6 (h : Header) (hm : (h.mapper &&& 0xF).toUInt8 < 16) :
    h.byte6 >>> 4 = (h.mapper &&& 0xF).toUInt8 ∧
    (h.byte6 &&& 8 != 0) = decide (h.mirroring = .fourScreen) ∧
    (h.byte6 &&& 4 != 0) = h.trainer ∧ (h.byte6 &&& 2 != 0) = h.battery ∧
    (h.byte6 &&& 1 != 0) = decide (h.mirroring = .vertical) := by
  unfold Header.byte6
  generalize (h.mapper &&& 0xF).toUInt8 = m at hm ⊢
  by_cases hf : h.mirroring = .fourScreen <;> by_cases hv : h.mirroring = .vertical <;>
    cases h.trainer <;> cases h.battery <;>
    simp only [hf, hv, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;>
    revert m <;> decide +kernel

/-- Byte 7 read back: mapper bits 4–7, the NES 2.0 id and the console type. -/
theorem ines_byte7 (h : Header) (hm : ((h.mapper >>> 4) &&& 0xF).toUInt8 < 16)
    (hc : h.consoleType < 4) :
    h.byte7 >>> 4 = ((h.mapper >>> 4) &&& 0xF).toUInt8 ∧ h.byte7 &&& 3 = h.consoleType ∧
    (h.byte7 &&& 0x0C == 0x08) = h.nes2 ∧ (h.byte7 &&& 0x0C == 0x04) = false := by
  unfold Header.byte7
  generalize ((h.mapper >>> 4) &&& 0xF).toUInt8 = m at hm ⊢
  generalize h.consoleType = c at hc ⊢
  cases h.nes2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> revert m c <;> decide +kernel

private theorem ines_lt_one : ∀ x : UInt8, x < 1 → x = 0 := by decide
private theorem ines_and3 : ∀ x : UInt8, x < 4 → x &&& 3 = x := by decide
private theorem ines_and3F : ∀ x : UInt8, x < 64 → x &&& 0x3F = x := by decide

theorem decode_encode (h : Header) (wf : h.WF) :
    decode h.prgBanks.toUInt8 h.chrBanks.toUInt8 h.byte6 h.byte7
      (((h.mapper >>> 8) &&& 0xF).toUInt8 ||| (h.submapper <<< 4))
      (((h.prgBanks >>> 8) &&& 0xF).toUInt8 ||| (((h.chrBanks >>> 8) &&& 0xF).toUInt8 <<< 4))
      (h.prgRamShift ||| (h.prgNvramShift <<< 4)) (h.chrRamShift ||| (h.chrNvramShift <<< 4))
      h.timing h.systemType h.miscRoms h.expansion = h := by
  obtain ⟨hmir, hct, hprg, hchr, hmap, hsub, hprs, hpns, hcrs, hcns, htim, hsys, hmisc,
    hexp⟩ := wf
  have h4096 : ∀ {x : UInt16} {b : Bool}, x < (if b then 4096 else 256) → x < 4096 := by
    intro x b hx; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hx
    · have : x.toNat < 256 := hx; show x.toNat < 4096; omega
    · exact hx
  have h16 : ∀ {x : UInt8} {b : Bool}, x < (if b then 16 else 1) → x < 16 := by
    intro x b hx; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hx
    · have : x.toNat < 1 := hx; show x.toNat < 16; omega
    · exact hx
  obtain ⟨e6m, e6f, e6t, e6b, e6v⟩ := ines_byte6 h (ines_nibble0_lt (h4096 hmap))
  obtain ⟨e7m, e7c, e7n, e7a⟩ := ines_byte7 h (ines_nibble1_lt (h4096 hmap)) hct
  obtain ⟨e8l, e8h⟩ := ines_pack_nibbles _ _ (ines_nibble2_lt (h4096 hmap)) (h16 hsub)
  obtain ⟨e9l, e9h⟩ := ines_pack_nibbles _ _ (ines_nibble2_lt (h4096 hprg))
    (ines_nibble2_lt (h4096 hchr))
  obtain ⟨e10l, e10h⟩ := ines_pack_nibbles _ _ (h16 hprs) (h16 hpns)
  obtain ⟨e11l, e11h⟩ := ines_pack_nibbles _ _ (h16 hcrs) (h16 hcns)
  simp only [decode, e6m, e6f, e6t, e6b, e6v, e7m, e7c, e7n, e7a, e8l, e8h, e9l, e9h, e10l,
    e10h, e11l, e11h]
  obtain ⟨prg, chr, mapper, sub, mir, bat, tr, ct, n2, prs, pns, crs, cns, tim, sys, misc,
    exp⟩ := h
  simp only at *
  cases n2
  · simp only [↓reduceIte, Bool.false_eq_true] at *
    obtain rfl := ines_lt_one _ hsub
    obtain rfl := ines_lt_one _ hprs
    obtain rfl := ines_lt_one _ hpns
    obtain rfl := ines_lt_one _ hcrs
    obtain rfl := ines_lt_one _ hcns
    obtain rfl := ines_lt_one _ htim
    obtain rfl := ines_lt_one _ hsys
    obtain rfl := ines_lt_one _ hmisc
    obtain rfl := ines_lt_one _ hexp
    rw [ines_toUInt8_toUInt16 hprg, ines_toUInt8_toUInt16 hchr, ines_join_nibbles8 hmap]
    rcases hmir with rfl | rfl | rfl <;> rfl
  · simp only [↓reduceIte] at *
    rw [ines_join_byte_nibble hprg, ines_join_byte_nibble hchr, ines_join_nibbles hmap,
      ines_and3 _ htim, ines_and3 _ hmisc, ines_and3F _ hexp]
    rcases hmir with rfl | rfl | rfl <;> rfl

theorem parse_serialize (h : Header) (wf : h.WF) : parse (serialize h) = some h := by
  have hs : 16 ≤ (serialize h).size := Nat.le_refl _
  rw [parse, dite_eq_left hs]
  show (if magicOk 0x4E 0x45 0x53 0x1A then some (decode h.prgBanks.toUInt8 h.chrBanks.toUInt8
      h.byte6 h.byte7 (((h.mapper >>> 8) &&& 0xF).toUInt8 ||| (h.submapper <<< 4))
      (((h.prgBanks >>> 8) &&& 0xF).toUInt8 ||| (((h.chrBanks >>> 8) &&& 0xF).toUInt8 <<< 4))
      (h.prgRamShift ||| (h.prgNvramShift <<< 4)) (h.chrRamShift ||| (h.chrNvramShift <<< 4))
      h.timing h.systemType h.miscRoms h.expansion) else none) = some h
  rw [decode_encode h wf]; rfl

theorem serialize_size (h : Header) : (serialize h).size = 16 := rfl

theorem parse_of_short (b : ByteArray) (hb : b.size < 16) : parse b = none := by
  simp [parse, Nat.not_le.mpr hb]

theorem parse_of_bad_magic (b : ByteArray) (hb : 4 ≤ b.size)
    (bad : ¬ (b[0] = 0x4E ∧ b[1] = 0x45 ∧ b[2] = 0x53 ∧ b[3] = 0x1A)) : parse b = none := by
  unfold parse
  split
  · rw [ite_eq_right]
    simp only [magicOk, Bool.and_eq_true, beq_iff_eq]
    intro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact bad ⟨h0, h1, h2, h3⟩
  · rfl

end Nes.Cart
