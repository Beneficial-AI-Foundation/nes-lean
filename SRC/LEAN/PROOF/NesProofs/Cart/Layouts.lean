import CODE.Nes.Cart.Mapper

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

namespace Nes.Cart

private theorem layouts_and_3fff (a : UInt16) : (a &&& 0x3FFF).toNat = a.toNat % 16384 := by
  rw [UInt16.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 14

private theorem layouts_and_7fff (a : UInt16) : (a &&& 0x7FFF).toNat = a.toNat % 32768 := by
  rw [UInt16.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 15

private theorem layouts_and_7 (x : UInt8) : (x &&& 7).toNat = x.toNat % 8 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem layouts_and_f (x : UInt8) : (x &&& 0x0F).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

/-- A cartridge write reaches the board's registers whatever the program RAM does with it. -/
private theorem layouts_cpuWrite_mapper (c : Cart) (a : UInt16) (v : UInt8) (cyc : UInt64) :
    (c.cpuWrite a v cyc).st.mapper = c.st.mapper.regWrite c.rom a v cyc := by
  simp only [Cart.cpuWrite, CartState.cpuWrite]
  split <;> rfl

end Nes.Cart

namespace Nes.Cart.Uxrom

/-- UxROM: the selected bank at $8000, the last bank at $C000. -/
theorem uxrom_prg_banks :
    ∀ (rom : Rom) (s : Uxrom.State) (a : UInt16),
    (0x8000 ≤ a → a < 0xC000 → (Uxrom.prgOffset rom s a).val =
      (s.bank.toNat * 16384 + (a.toNat - 0x8000)) % rom.prg.size) ∧
    (0xC000 ≤ a → rom.prg.size % 16384 = 0 → (Uxrom.prgOffset rom s a).val =
      rom.prg.size - 16384 + (a.toNat - 0xC000)) := by
  intro rom s a
  have hu := a.toNat_lt
  have hp := rom.prg_pos
  constructor
  · intro h1 h2
    have h1' : 32768 ≤ a.toNat := h1
    have h2' : a.toNat < 49152 := h2
    simp only [prgOffset, layouts_and_3fff, ite_eq_left h2]
    exact congrArg (· % rom.prg.size) (by omega)
  · intro h1 hs
    have h1' : 49152 ≤ a.toNat := h1
    have hn : ¬ a < 0xC000 := fun h => by
      have h' : a.toNat < 49152 := h
      omega
    simp only [prgOffset, layouts_and_3fff, ite_eq_right hn, banks]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- UxROM: a write at $8000 or above latches the bank, with the bus conflict. -/
theorem uxrom_bank_select :
    ∀ (c : Cart) (s : Uxrom.State) (a : UInt16) (v ob : UInt8) (cyc : UInt64),
    c.st.mapper = .uxrom s → 0x8000 ≤ a →
    (c.cpuWrite a v cyc).st.mapper =
      .uxrom { bank := if c.rom.header.submapper = 1 then v else v &&& c.cpuRead a ob } := by
  intro c s a v ob cyc hm ha
  rw [layouts_cpuWrite_mapper, hm]
  simp [Cart.cpuRead, CartState.cpuRead, hm, ha, MapperState.regWrite, MapperState.prgOffset,
    Mapper.regWriteAt, Mapper.prgOffset, regWrite, busConflict]

end Nes.Cart.Uxrom

namespace Nes.Cart.Axrom

/-- AxROM: the 32 KB bank of the low three register bits. -/
theorem axrom_prg_banks :
    ∀ (rom : Rom) (s : Axrom.State) (a : UInt16), 0x8000 ≤ a →
    (Axrom.prgOffset rom s a).val =
      (s.reg.toNat % 8 * 32768 + (a.toNat - 0x8000)) % rom.prg.size := by
  intro rom s a ha
  have hu := a.toNat_lt
  have h1 : 32768 ≤ a.toNat := ha
  simp only [prgOffset, layouts_and_7fff, layouts_and_7]
  exact congrArg (· % rom.prg.size) (by omega)

/-- AxROM: a write at $8000 or above latches the register. -/
theorem axrom_bank_select :
    ∀ (c : Cart) (s : Axrom.State) (a : UInt16) (v ob : UInt8) (cyc : UInt64),
    c.st.mapper = .axrom s → 0x8000 ≤ a →
    (c.cpuWrite a v cyc).st.mapper =
      .axrom { reg := (if c.rom.header.submapper = 2 then v &&& c.cpuRead a ob else v) &&& 0x17 } := by
  intro c s a v ob cyc hm ha
  rw [layouts_cpuWrite_mapper, hm]
  simp [Cart.cpuRead, CartState.cpuRead, hm, ha, MapperState.regWrite, MapperState.prgOffset,
    Mapper.regWriteAt, Mapper.prgOffset, regWrite, busConflict]

end Nes.Cart.Axrom

namespace Nes.Cart.Mmc1

private theorem layouts_mode (s : State) : (prgMode s).toNat = s.control.toNat / 4 % 4 := by
  have h : ∀ i : Fin 256, (((UInt8.ofNat i.val) >>> 2) &&& 3).toNat =
      (UInt8.ofNat i.val).toNat / 4 % 4 := by decide +kernel
  simpa [prgMode] using h ⟨s.control.toNat, s.control.toNat_lt⟩

private theorem layouts_bit4 (x : UInt8) : (x &&& 0x10 != 0) = (x.toNat / 16 % 2 == 1) := by
  have h : ∀ i : Fin 256, ((UInt8.ofNat i.val) &&& 0x10 != 0) =
      ((UInt8.ofNat i.val).toNat / 16 % 2 == 1) := by decide +kernel
  simpa using h ⟨x.toNat, x.toNat_lt⟩

/-- The code's offset with the mode, bank and outer bank read off as plain numbers. -/
private theorem layouts_offset (rom : Rom) (s : State) (a : UInt16) :
    (prgOffset rom s a).val =
      ((if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0) +
        (if s.control.toNat / 4 % 4 < 2 then
            s.prg.toNat % 16 / 2 * 2 + (if 49152 ≤ a.toNat then 1 else 0)
          else if s.control.toNat / 4 % 4 = 2 then
            (if 49152 ≤ a.toNat then s.prg.toNat % 16 else 0)
          else if 49152 ≤ a.toNat then
            (if 16 ≤ rom.prg.size / 16384 then 15 else rom.prg.size / 16384 - 1)
          else s.prg.toNat % 16) * 16384 + a.toNat % 16384) % rom.prg.size := by
  have hlt : (prgMode s < 2) = (s.control.toNat / 4 % 4 < 2) := by
    rw [UInt8.lt_iff_toNat_lt, layouts_mode]; rfl
  have heq : (prgMode s == 2) = decide (s.control.toNat / 4 % 4 = 2) := by
    rw [← layouts_mode, Bool.eq_iff_iff]
    simp [← UInt8.toNat_inj]
  have hhi : ((0xC000 : UInt16) ≤ a) = (49152 ≤ a.toNat) := rfl
  simp only [prgOffset, layouts_and_3fff, layouts_and_f, layouts_bit4, hlt, heq, hhi, banks]
  have hb : s.chr0.toNat / 16 % 2 = 0 ∨ s.chr0.toNat / 16 % 2 = 1 := by omega
  by_cases h : 262144 < rom.prg.size <;> rcases hb with hb | hb <;> simp [h, hb, Nat.add_mul]

/-- MMC1 modes 0 and 1: one 32 KB bank. -/
theorem mmc1_prg_32k :
    ∀ (rom : Rom) (s : Mmc1.State) (a : UInt16), s.control.toNat / 4 % 4 ≤ 1 → 0x8000 ≤ a →
    let outer := if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0
    (Mmc1.prgOffset rom s a).val =
      (outer + s.prg.toNat % 16 / 2 * 32768 + (a.toNat - 0x8000)) % rom.prg.size := by
  intro rom s a hm ha
  have hu := a.toNat_lt
  have h1 : 32768 ≤ a.toNat := ha
  dsimp only
  rw [layouts_offset, ite_eq_left (by omega : s.control.toNat / 4 % 4 < 2)]
  refine congrArg (· % rom.prg.size) ?_
  split <;> split <;> omega

/-- MMC1 mode 2: the first bank fixed at $8000. -/
theorem mmc1_prg_first_fixed :
    ∀ (rom : Rom) (s : Mmc1.State) (a : UInt16), s.control.toNat / 4 % 4 = 2 →
    let outer := if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0
    (0x8000 ≤ a → a < 0xC000 → rom.prg.size % 16384 = 0 → (Mmc1.prgOffset rom s a).val =
      outer + (a.toNat - 0x8000)) ∧
    (0xC000 ≤ a → (Mmc1.prgOffset rom s a).val =
      (outer + s.prg.toNat % 16 * 16384 + (a.toNat - 0xC000)) % rom.prg.size) := by
  intro rom s a hm
  have hu := a.toNat_lt
  have hp := rom.prg_pos
  dsimp only
  rw [layouts_offset, ite_eq_right (by omega : ¬ s.control.toNat / 4 % 4 < 2), ite_eq_left hm]
  constructor
  · intro h1 h2 hs
    have h1' : 32768 ≤ a.toNat := h1
    have h2' : a.toNat < 49152 := h2
    rw [ite_eq_right (by omega : ¬ 49152 ≤ a.toNat), Nat.mod_eq_of_lt (by split <;> omega)]
    omega
  · intro h1
    have h1' : 49152 ≤ a.toNat := h1
    rw [ite_eq_left h1']
    exact congrArg (· % rom.prg.size) (by omega)

/-- MMC1 mode 3: the last bank (of the chosen 256 KB) fixed at $C000. -/
theorem mmc1_prg_last_fixed :
    ∀ (rom : Rom) (s : Mmc1.State) (a : UInt16), s.control.toNat / 4 % 4 = 3 →
    let outer := if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0
    (0x8000 ≤ a → a < 0xC000 → (Mmc1.prgOffset rom s a).val =
      (outer + s.prg.toNat % 16 * 16384 + (a.toNat - 0x8000)) % rom.prg.size) ∧
    (0xC000 ≤ a → rom.prg.size % 16384 = 0 →
      (rom.prg.size ≤ 262144 → (Mmc1.prgOffset rom s a).val =
        rom.prg.size - 16384 + (a.toNat - 0xC000)) ∧
      (262144 < rom.prg.size → s.chr0.toNat / 16 % 2 = 0 → (Mmc1.prgOffset rom s a).val =
        15 * 16384 + (a.toNat - 0xC000)) ∧
      (262144 < rom.prg.size → s.chr0.toNat / 16 % 2 = 1 → (Mmc1.prgOffset rom s a).val =
        (31 * 16384 + (a.toNat - 0xC000)) % rom.prg.size)) := by
  intro rom s a hm
  have hu := a.toNat_lt
  have hp := rom.prg_pos
  dsimp only
  rw [layouts_offset, ite_eq_right (by omega : ¬ s.control.toNat / 4 % 4 < 2),
    ite_eq_right (by omega : ¬ s.control.toNat / 4 % 4 = 2)]
  constructor
  · intro h1 h2
    have h1' : 32768 ≤ a.toNat := h1
    have h2' : a.toNat < 49152 := h2
    rw [ite_eq_right (by omega : ¬ 49152 ≤ a.toNat)]
    exact congrArg (· % rom.prg.size) (by omega)
  · intro h1 hs
    have h1' : 49152 ≤ a.toNat := h1
    rw [ite_eq_left h1']
    refine ⟨fun h => ?_, fun h hb => ?_, fun h hb => ?_⟩
    · rw [ite_eq_right (by omega : ¬ 262144 < rom.prg.size), Nat.mod_eq_of_lt (by split <;> omega)]
      split <;> omega
    · rw [ite_eq_left h, hb, ite_eq_left (by omega : 16 ≤ rom.prg.size / 16384),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_left h, hb, ite_eq_left (by omega : 16 ≤ rom.prg.size / 16384)]
      exact congrArg (· % rom.prg.size) (by omega)

end Nes.Cart.Mmc1
