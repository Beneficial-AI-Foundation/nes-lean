import SPEC.NesSpec.SECONDARY_SPECS.CartridgeBus

-- Retain the hypothesis names of the original bank bounds.
set_option linter.unusedVariables false

/-! # Memory bounds -/

namespace Nes.Cart.Cart

/-- A processor read at $8000 or above returns the program ROM byte at the mapper's offset. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.cpuRead_prg : Prop :=
  ∀ (c : Cart) (a : UInt16) (ob : UInt8), 0x8000 ≤ a →
    c.cpuRead a ob = c.rom.prg[c.st.mapper.prgOffset c.rom a]

/-- With graphics ROM present, the picture chip reads the ROM byte at the mapper's offset. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.ppuRead_chrRom : Prop :=
  ∀ (c : Cart) (a : UInt16) (hchr : c.rom.chr.size ≠ 0),
    c.ppuRead a = c.rom.chr[(c.st.mapper.chrOffset c.rom a).val]'
      (Rom.chrLen_of_ne_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt)

/-- Without graphics ROM, the picture chip reads the RAM byte at the mapper's offset. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.ppuRead_chrRam : Prop :=
  ∀ (c : Cart) (a : UInt16) (hchr : c.rom.chr.size = 0),
    c.ppuRead a = c.st.chrRam[(c.st.mapper.chrOffset c.rom a).val]'
      (c.st.chrRam_size ▸ Rom.chrLen_of_eq_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt)

end Nes.Cart.Cart

namespace Nes.Cart.Cnrom
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On CNROM cartridges, a write that selects a graphics bank always selects a bank number within the cartridge's bank mask. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_le : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : 0x8000 ≤ a),
    (regWrite rom s a v).bank ≤ bankMask rom
end Nes.Cart.Cnrom

namespace Nes.Cart.Cnrom
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On CNROM cartridges whose graphics data is 8 KB times a power of two (up to 256 banks), a bank-select write always selects an existing bank. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_lt : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : 0x8000 ≤ a) (k : Nat) (hk : k ≤ 8) (h : rom.chrLen = 8192 * 2 ^ k),
    (regWrite rom s a v).bank.toNat < 2 ^ k
end Nes.Cart.Cnrom

namespace Nes.Cart.Cnrom
/-- The CNROM bank bound holds for any power-of-two number of 8 KB banks. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_lt_all : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8), 0x8000 ≤ a → ∀ k : Nat,
    rom.chrLen = 8192 * 2 ^ k → (regWrite rom s a v).bank.toNat < 2 ^ k
end Nes.Cart.Cnrom

/--PRIMARY SPEC
For every supported cartridge type and any bank settings, the byte a processor read from $8000 to $FFFF returns lies inside the program ROM, and the byte a picture-chip graphics read returns lies inside the graphics ROM or, when there is none, the graphics RAM; the console sends these reads to the cartridge. On CNROM, a bank-select write keeps the bank number within the cartridge's bank mask, and when the graphics data is 8 KB times a power of two it always selects an existing bank. Which byte each read returns is stated by the cartridge-reads spec in Correctness.
-/
def NesSpec.cartridge_reads_stay_in_bounds : Prop :=
  NesSpec.Parts.cartridge_reads_stay_in_bounds.cpuRead_prg
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.ppuRead_chrRom
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.ppuRead_chrRam
  ∧ NesSpec.cart_bus
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_le
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_lt_all
