import CODE.Nes.Cart.Mappers.CNROM

namespace Nes.Cart.Nrom

/-- The low 15 address bits count from $8000. Only the program size determines wraparound. -/
theorem nrom_prg_linear (rom : Rom) (s : State) (a : UInt16) (ha : 0x8000 ≤ a) :
    (prgOffset rom s a).val = (a.toNat - 0x8000) % rom.prg.size := by
  have hu := a.toNat_lt
  have hl : 32768 ≤ a.toNat := ha
  have hm : (a &&& 0x7FFF).toNat = a.toNat % 32768 := by
    rw [UInt16.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 15
  simp only [prgOffset, hm]
  exact congrArg (· % rom.prg.size) (by omega)

end Nes.Cart.Nrom

namespace Nes.Cart.Cnrom

/-- CNROM reduces the banked address modulo the graphics size even for partial banks. -/
theorem chrOffset_wrap (rom : Rom) (s : State) (a : UInt16) (ha : a < 0x2000) :
    (chrOffset rom s a).val = (s.bank.toNat * 8192 + a.toNat) % rom.chrLen := by
  have hm : (a &&& 0x1FFF).toNat = a.toNat % 8192 := by
    rw [UInt16.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 13
  simp only [chrOffset, hm, Nat.mod_eq_of_lt (show a.toNat < 8192 from ha)]

end Nes.Cart.Cnrom
