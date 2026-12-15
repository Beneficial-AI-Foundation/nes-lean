import PROOF.NesProofs.Cart.Banks

/-!
# Cartridge reads at the mapper's bounded offsets

The mapper supplies an index into program ROM or graphics memory. The read equations
identify the byte returned, including the case where graphics memory is RAM.
-/

namespace Nes.Cart

theorem Cart.cpuRead_prg (c : Cart) (a : UInt16) (ob : UInt8) (ha : 0x8000 ≤ a) :
    c.cpuRead a ob = c.rom.prg[c.st.mapper.prgOffset c.rom a] := by
  simp only [Cart.cpuRead, CartState.cpuRead, ha, ↓reduceIte]

theorem Cart.ppuRead_chrRom (c : Cart) (a : UInt16) (hchr : c.rom.chr.size ≠ 0) :
    c.ppuRead a = c.rom.chr[(c.st.mapper.chrOffset c.rom a).val]'
      (Rom.chrLen_of_ne_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt) := by
  simp only [Cart.ppuRead, CartState.ppuRead, hchr, ↓reduceDIte]

theorem Cart.ppuRead_chrRam (c : Cart) (a : UInt16) (hchr : c.rom.chr.size = 0) :
    c.ppuRead a = c.st.chrRam[(c.st.mapper.chrOffset c.rom a).val]'
      (c.st.chrRam_size ▸ Rom.chrLen_of_eq_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt) := by
  simp only [Cart.ppuRead, CartState.ppuRead, hchr, ↓reduceDIte]

/-- With more than 256 banks the eight-bit bank register itself limits the index. -/
theorem Cnrom.regWrite_bank_lt_all (rom : Rom) (s : Cnrom.State) (a : UInt16) (v : UInt8)
    (ha : 0x8000 ≤ a) (k : Nat) (h : rom.chrLen = 8192 * 2 ^ k) :
    (Cnrom.regWrite rom s a v).bank.toNat < 2 ^ k := by
  by_cases hk : k ≤ 8
  · exact Cnrom.regWrite_bank_lt rom s a v ha k hk h
  · have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le (UInt8.toNat_lt _) hp

end Nes.Cart
