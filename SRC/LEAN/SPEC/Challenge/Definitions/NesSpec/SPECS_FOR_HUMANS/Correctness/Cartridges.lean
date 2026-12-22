import CODE.Nes
import SPEC.NesSpec.Model.Apu.Dmc
import SPEC.NesSpec.Model.Apu.FrameCounter
import SPEC.NesSpec.Model.Apu.Mixer
import SPEC.NesSpec.Model.Apu.Units
import SPEC.NesSpec.Model.Bus.RomImmutable
import SPEC.NesSpec.Model.Cart.MMC1
import SPEC.NesSpec.Model.Cpu.Conformance
import SPEC.NesSpec.Model.Cpu.Decode
import SPEC.NesSpec.Model.Cpu.Interrupts
import SPEC.NesSpec.Model.Cpu.InterruptsHijack
import SPEC.NesSpec.Model.Cpu.InterruptsLatency
import SPEC.NesSpec.Model.Cpu.Refinement.Classes
import SPEC.NesSpec.Model.Cpu.Refinement.Core
import SPEC.NesSpec.Model.Cpu.Refinement.Prefix
import SPEC.NesSpec.Model.Cpu.Stack
import SPEC.NesSpec.Model.Hoare.Examples.Homebrew
import SPEC.NesSpec.Model.Hoare.Logic
import SPEC.NesSpec.Model.Hoare.Rules
import SPEC.NesSpec.Model.Hoare.Tactics
import SPEC.NesSpec.Model.Input.Controller
import SPEC.NesSpec.Model.Ppu.Sprites
import SPEC.NesSpec.Model.Ppu.Timing
import SPEC.NesSpec.Model.System.Clock
import SPEC.NesSpec.Model.System.Dma
import SPEC.NesSpec.Model.System.Interrupts
import SPEC.NesSpec.SECONDARY_SPECS.CartridgeBus
import SPEC.NesSpec.SECONDARY_SPECS.FrameRunner
import SPEC.NesSpec.SECONDARY_SPECS.InterruptWiring

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Cartridges

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cart
/--PRIMARY SPEC
The cartridge loader accepts a file made of a well-formed, serialized iNES 1.0 header without a trainer for mapper 0, 1, 2, 3, 4 or 7, followed by exactly the program and graphics data the header announces, provided the program data is nonempty. The cartridge holds exactly those program and graphics bytes.
-/
def _root_.NesSpec.valid_files_load : Prop :=
  ∀ (h : Header) (prg chr : ByteArray), h.WF → h.trainer = false → h.nes2 = false →
    prg.size = h.prgRomSize → 0 < prg.size → chr.size = h.chrRomSize →
    h.mapper ∈ [0, 1, 2, 3, 4, 7] →
    ∃ c : Cart, Cart.load (serialize h ++ prg ++ chr) = .ok c ∧ c.rom.prg = prg ∧ c.rom.chr = chr
end Nes.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On the simplest cartridge type (NROM), after any sequence of reads and writes, a processor read from $8000 upwards returns the game's program data at the fixed place for that address. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.run_cpuRead_prg_nrom : Prop :=
  ∀ (c : Cart) (ops : List BusOp) (s : Nrom.State) (hm : c.st.mapper = .nrom s) (a : UInt16) (ha : 0x8000 ≤ a) (ob : UInt8),
    (c.run ops).cpuRead a ob = c.rom.prg[Nrom.prgOffset c.rom s a]
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On the simplest cartridge type (NROM) with graphics data, after any sequence of reads and writes, a picture-chip read returns the game's graphics data at the fixed place for that address. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.run_ppuRead_chr_nrom : Prop :=
  ∀ (c : Cart) (ops : List BusOp) (s : Nrom.State) (hm : c.st.mapper = .nrom s) (hchr : c.rom.chr.size ≠ 0) (a : UInt16),
    (c.run ops).ppuRead a =
    c.rom.chr[(Nrom.chrOffset c.rom s a).val]'
      (Rom.chrLen_of_ne_zero hchr ▸ (Nrom.chrOffset c.rom s a).isLt)
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: After any sequence of reads and writes, a processor read from $8000 upwards returns the game's original program data, at the place the cartridge chip currently selects. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.run_cpuRead_prg : Prop :=
  ∀ (c : Cart) (ops : List BusOp) (a : UInt16) (ha : 0x8000 ≤ a) (ob : UInt8),
    (c.run ops).cpuRead a ob = c.rom.prg[(c.run ops).st.mapper.prgOffset c.rom a]
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: After any sequence of reads and writes, a picture-chip read returns the game's original graphics data (when the game has graphics data), at the place the cartridge chip currently selects. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.run_ppuRead_chr : Prop :=
  ∀ (c : Cart) (ops : List BusOp) (hchr : c.rom.chr.size ≠ 0) (a : UInt16),
    (c.run ops).ppuRead a =
    c.rom.chr[((c.run ops).st.mapper.chrOffset c.rom a).val]'
      (Rom.chrLen_of_ne_zero hchr ▸ ((c.run ops).st.mapper.chrOffset c.rom a).isLt)
end Nes.Cart.Cart

namespace Nes.Cart.Nrom
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On the simplest cartridge type (NROM) with 16 KB of program data, the upper 16 KB of the program area repeats the lower 16 KB. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.prgOffset_16k_mirror : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (h : rom.prg.size = 16384) (ha : 0x8000 ≤ a) (hb : a < 0xC000),
    prgOffset rom s (a + 0x4000) = prgOffset rom s a
end Nes.Cart.Nrom

namespace Nes.Cart.Cnrom
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On CNROM cartridges whose graphics data is 8 KB times a power of two, with an existing bank selected, a graphics read at an address below $2000 reads that bank at that address. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.chrOffset_banked : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (k : Nat) (h : rom.chrLen = 8192 * 2 ^ k) (hb : s.bank.toNat < 2 ^ k) (ha : a < 0x2000),
    (chrOffset rom s a).val = s.bank.toNat * 8192 + a.toNat

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: For any CNROM graphics size, the offset within the selected bank wraps at the end of graphics memory. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.chrOffset_wrap : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16), a < 0x2000 →
    (chrOffset rom s a).val = (s.bank.toNat * 8192 + a.toNat) % rom.chrLen
end Nes.Cart.Cnrom

namespace Nes.Cart
/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: NROM counts program bytes from $8000 and wraps at the size of the program. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.nrom_prg_linear : Prop :=
  ∀ (rom : Rom) (s : Nrom.State) (a : UInt16), 0x8000 ≤ a →
    (Nrom.prgOffset rom s a).val = (a.toNat - 0x8000) % rom.prg.size

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On MMC3 with a power-of-two number of 8 KB program banks (at least two), $E000–$FFFF always addresses the last bank. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.mmc3_reset_vector_bank : Prop :=
  ∀ (rom : Rom) (s : Mmc3.State) (a : UInt16) (k : Nat), 1 ≤ k → rom.prg.size = 8192 * 2 ^ k →
    0xE000 ≤ a → (Mmc3.prgOffset rom s a).val = rom.prg.size - 8192 + (a.toNat - 0xE000)

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On UxROM, $8000–$BFFF reads the selected 16 KB program bank, wrapping at the program size, and with a whole number of 16 KB banks $C000–$FFFF always reads the last one. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.uxrom_prg_banks : Prop :=
  ∀ (rom : Rom) (s : Uxrom.State) (a : UInt16),
    (0x8000 ≤ a → a < 0xC000 → (Uxrom.prgOffset rom s a).val =
      (s.bank.toNat * 16384 + (a.toNat - 0x8000)) % rom.prg.size) ∧
    (0xC000 ≤ a → rom.prg.size % 16384 = 0 → (Uxrom.prgOffset rom s a).val =
      rom.prg.size - 16384 + (a.toNat - 0xC000))

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On UxROM, a write at $8000 or above selects the bank whose number is the written value, ANDed with the program byte read at that address unless the file header names submapper 1 (no bus conflict). -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.uxrom_bank_select : Prop :=
  ∀ (c : Cart) (s : Uxrom.State) (a : UInt16) (v ob : UInt8) (cyc : UInt64),
    c.st.mapper = .uxrom s → 0x8000 ≤ a →
    (c.cpuWrite a v cyc).st.mapper =
      .uxrom { bank := if c.rom.header.submapper = 1 then v else v &&& c.cpuRead a ob }

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On AxROM, $8000–$FFFF reads the 32 KB program bank given by the low three register bits, wrapping at the program size. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.axrom_prg_banks : Prop :=
  ∀ (rom : Rom) (s : Axrom.State) (a : UInt16), 0x8000 ≤ a →
    (Axrom.prgOffset rom s a).val =
      (s.reg.toNat % 8 * 32768 + (a.toNat - 0x8000)) % rom.prg.size

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On AxROM, a write at $8000 or above stores bits 0–2 (program bank) and 4 (screen page) of the written value, first ANDed with the program byte read at that address only if the file header names submapper 2 (bus conflict). -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.axrom_bank_select : Prop :=
  ∀ (c : Cart) (s : Axrom.State) (a : UInt16) (v ob : UInt8) (cyc : UInt64),
    c.st.mapper = .axrom s → 0x8000 ≤ a →
    (c.cpuWrite a v cyc).st.mapper =
      .axrom { reg := (if c.rom.header.submapper = 2 then v &&& c.cpuRead a ob else v) &&& 0x17 }

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On MMC1 in program modes 0 and 1 (control bits 2–3), $8000–$FFFF reads one 32 KB bank, chosen by the program register's low four bits with the lowest ignored; above 256 KB of program, bit 4 of the first graphics register adds 256 KB; the place wraps at the program size. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_32k : Prop :=
  ∀ (rom : Rom) (s : Mmc1.State) (a : UInt16), s.control.toNat / 4 % 4 ≤ 1 → 0x8000 ≤ a →
    let outer := if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0
    (Mmc1.prgOffset rom s a).val =
      (outer + s.prg.toNat % 16 / 2 * 32768 + (a.toNat - 0x8000)) % rom.prg.size

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On MMC1 in program mode 2, with a whole number of 16 KB banks, $8000–$BFFF reads the first 16 KB bank (above 256 KB of program, the first of the 256 KB half chosen by bit 4 of the first graphics register), and $C000–$FFFF reads the selected 16 KB bank of that half, wrapping at the program size. -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_first_fixed : Prop :=
  ∀ (rom : Rom) (s : Mmc1.State) (a : UInt16), s.control.toNat / 4 % 4 = 2 →
    let outer := if 262144 < rom.prg.size then s.chr0.toNat / 16 % 2 * 262144 else 0
    (0x8000 ≤ a → a < 0xC000 → rom.prg.size % 16384 = 0 → (Mmc1.prgOffset rom s a).val =
      outer + (a.toNat - 0x8000)) ∧
    (0xC000 ≤ a → (Mmc1.prgOffset rom s a).val =
      (outer + s.prg.toNat % 16 * 16384 + (a.toNat - 0xC000)) % rom.prg.size)

/-- One part of `NesSpec.cartridge_reads_return_original_bytes`: On MMC1 in program mode 3, $8000–$BFFF reads the selected 16 KB bank (of the chosen 256 KB half), wrapping at the program size; with a whole number of 16 KB banks, $C000–$FFFF reads the last bank up to 256 KB of program, and above that bank 15 or, with bit 4 of the first graphics register set, bank 31, wrapping at the program size (at 512 KB, bank 31 is the last). -/
def _root_.NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_last_fixed : Prop :=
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
        (31 * 16384 + (a.toNat - 0xC000)) % rom.prg.size))
end Nes.Cart

/--PRIMARY SPEC
After any sequence of cartridge reads and writes, a processor read from $8000 upward returns the game's original program byte, and a picture-chip read the original graphics ROM byte (when the game has graphics ROM), at the place the cartridge's current bank settings select; the console sends these reads to the cartridge, runs each frame as clock steps and, outside memory copies, gives the processor the data on the bus. Which byte that is: on NROM, the program byte counted from $8000, wrapping at the program size (so 16 KB of program appears twice); on CNROM, the graphics byte at the selected 8 KB bank plus the address, wrapping at the end of graphics memory; on MMC3 with a power-of-two number of 8 KB program banks (at least two), $E000 to $FFFF reads the last bank; on UxROM, $8000 to $BFFF reads the selected 16 KB program bank and $C000 to $FFFF always the last one; on AxROM, $8000 to $FFFF reads the selected 32 KB bank, one of eight. On MMC1 the program mode decides: modes 0 and 1 read one 32 KB bank at $8000 (the lowest bit of the bank number is ignored), mode 2 keeps the first 16 KB bank at $8000 and reads the selected one at $C000, and mode 3 reads the selected one at $8000 and keeps the last at $C000. With more than 256 KB of program, MMC1 does this inside the first or second 256 KB, as bit 4 of its first graphics register says, so the fixed banks are then the first and the sixteenth bank of that part. A selected bank beyond the end of the program wraps around at the program size, as does the sixteenth bank of the second 256 KB when the program is shorter than 512 KB. The statements about the fixed first and last banks of UxROM and MMC1 are for programs that are a whole number of 16 KB banks, as in every iNES 1.0 file. On UxROM and AxROM, a write at $8000 or above selects the bank: UxROM takes the whole written value as the bank number, AxROM its lowest three bits. The value is first ANDed with the program byte at the written address (a bus conflict) on UxROM unless the file header says submapper 1, and on AxROM only if it says submapper 2. Still not pinned down are, among others, the graphics banks of MMC1 and MMC3 and the other program banks of MMC3, and with 24 KB of CNROM graphics no bank-select write reaches the middle bank (Correctness README, Cartridge scope).
-/
def NesSpec.cartridge_reads_return_original_bytes : Prop :=
  NesSpec.Parts.cartridge_reads_return_original_bytes.run_cpuRead_prg_nrom
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.run_ppuRead_chr_nrom
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.run_cpuRead_prg
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.run_ppuRead_chr
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.prgOffset_16k_mirror
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.chrOffset_banked
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.chrOffset_wrap
  ∧ NesSpec.cart_bus
  ∧ NesSpec.T_SYS_4_step_cpu
  ∧ NesSpec.runFrame_steps
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.nrom_prg_linear
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.mmc3_reset_vector_bank
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.uxrom_prg_banks
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.uxrom_bank_select
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.axrom_prg_banks
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.axrom_bank_select
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_32k
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_first_fixed
  ∧ NesSpec.Parts.cartridge_reads_return_original_bytes.mmc1_prg_last_fixed

namespace Nes.Cart.Mmc1
/-- One part of `NesSpec.mmc1_loads_registers_one_bit_per_write`: On the MMC1 cartridge chip, five register writes with bit 7 clear, starting from an empty shift register, store the five data bits (first write = lowest bit) into the register chosen by the fifth write's address, and leave the shift register empty. -/
def _root_.NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_commit : Prop :=
  ∀ (rom : Rom) (s : State) (h₀ : s.shift = 0) (hc : s.count = 0) (a₁ a₂ a₃ a₄ a₅ : UInt16) (v₁ v₂ v₃ v₄ v₅ : UInt8) (ha₁ : 0x8000 ≤ a₁) (ha₂ : 0x8000 ≤ a₂) (ha₃ : 0x8000 ≤ a₃) (ha₄ : 0x8000 ≤ a₄) (ha₅ : 0x8000 ≤ a₅) (h₁ : v₁ &&& 0x80 = 0) (h₂ : v₂ &&& 0x80 = 0) (h₃ : v₃ &&& 0x80 = 0) (h₄ : v₄ &&& 0x80 = 0) (h₅ : v₅ &&& 0x80 = 0),
    let s' := regWrite rom (regWrite rom (regWrite rom (regWrite rom (regWrite rom s a₁ v₁)
      a₂ v₂) a₃ v₃) a₄ v₄) a₅ v₅
    getReg s' (regIdx a₅) = serialValue v₁ v₂ v₃ v₄ v₅ ∧ s'.shift = 0 ∧ s'.count = 0
end Nes.Cart.Mmc1

namespace Nes.Cart.Mmc1
/-- One part of `NesSpec.mmc1_loads_registers_one_bit_per_write`: On the MMC1 cartridge chip, a register write with bit 7 set empties the shift register and selects program-bank mode 3. -/
def _root_.NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_reset : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : 0x8000 ≤ a) (hv : v &&& 0x80 ≠ 0),
    (regWrite rom s a v).shift = 0 ∧ (regWrite rom s a v).count = 0 ∧
    prgMode (regWrite rom s a v) = 3
end Nes.Cart.Mmc1

namespace Nes.Cart.Mmc1
/-- One part of `NesSpec.mmc1_loads_registers_one_bit_per_write`: On the MMC1 cartridge chip, five register writes with bit 7 clear, starting from an empty shift register, change no register other than the one chosen by the fifth write's address. -/
def _root_.NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_commit_frame : Prop :=
  ∀ (rom : Rom) (s : State) (h₀ : s.shift = 0) (hc : s.count = 0) (a₁ a₂ a₃ a₄ a₅ : UInt16) (v₁ v₂ v₃ v₄ v₅ : UInt8) (ha₁ : 0x8000 ≤ a₁) (ha₂ : 0x8000 ≤ a₂) (ha₃ : 0x8000 ≤ a₃) (ha₄ : 0x8000 ≤ a₄) (ha₅ : 0x8000 ≤ a₅) (h₁ : v₁ &&& 0x80 = 0) (h₂ : v₂ &&& 0x80 = 0) (h₃ : v₃ &&& 0x80 = 0) (h₄ : v₄ &&& 0x80 = 0) (h₅ : v₅ &&& 0x80 = 0) (j : UInt16) (hj : j < 4) (hji : j ≠ regIdx a₅),
    getReg (regWrite rom (regWrite rom (regWrite rom (regWrite rom (regWrite rom s a₁ v₁)
      a₂ v₂) a₃ v₃) a₄ v₄) a₅ v₅) j = getReg s j
end Nes.Cart.Mmc1

namespace Nes.Cart.Mmc1
/-- One part of `NesSpec.mmc1_loads_registers_one_bit_per_write`: On the MMC1 cartridge chip, a register write with bit 7 set sets the control register's program-bank-mode bits ($0C) and keeps its other bits, and keeps the two graphics-bank registers and the program-bank register. -/
def _root_.NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_reset_frame : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : 0x8000 ≤ a) (hv : v &&& 0x80 ≠ 0),
    (regWrite rom s a v).control = s.control ||| 0x0C ∧ (regWrite rom s a v).chr0 = s.chr0 ∧
    (regWrite rom s a v).chr1 = s.chr1 ∧ (regWrite rom s a v).prg = s.prg
end Nes.Cart.Mmc1

namespace Nes.Cart.Mmc1
/-- One part of `NesSpec.mmc1_loads_registers_one_bit_per_write`: On the MMC1 cartridge chip, a register write on processor cycle c (the console passes its cycle counter; 0 means unknown) is ignored when c is not 0 and is the cycle right after the previous register write, and otherwise acts as an untimed write; either way the next cycle is remembered as c + 1. -/
def _root_.NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_timed : Prop :=
  (∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (c : UInt64) (h : c = 0 ∨ s.consecCycle ≠ c) (ha : 0x8000 ≤ a),
    regWriteAt rom s a v c = { regWrite rom s a v with consecCycle := c + 1 }) ∧
  (∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (c : UInt64) (hc : c ≠ 0) (hcc : s.consecCycle = c) (ha : 0x8000 ≤ a),
    regWriteAt rom s a v c = { s with consecCycle := c + 1 })
end Nes.Cart.Mmc1

/--PRIMARY SPEC
The MMC1 cartridge chip loads its registers one bit per write, as NESdev documents for the real chip: starting with nothing loaded, five writes of values below $80 deliver five data bits, lowest first, into the register chosen by the fifth write's address and change no other register. A write of $80 or more empties the load and selects program-bank mode 3, keeping the other control settings and the other registers. When the chip is told the processor cycle (0 means unknown and never filters), a write on the cycle right after the previous register write is ignored, so of the two back-to-back writes of an instruction such as INC $E000 only the first counts; that the console tells it its cycle counter is read from the code, not proved here.
-/
def NesSpec.mmc1_loads_registers_one_bit_per_write : Prop :=
  NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_commit
  ∧ NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_reset
  ∧ NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_commit_frame
  ∧ NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_reset_frame
  ∧ NesSpec.Parts.mmc1_loads_registers_one_bit_per_write.T_CART_3_timed

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, when the scanline counter is at 1, no reload is pending and its interrupt is enabled, the next counted rising edge of picture-chip address line A12 brings the counter to 0 and raises the interrupt. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_fires : Prop :=
  ∀ (s : State) (hgap : a12Gap ≤ s.lowDots) (hc : s.irqCounter = 1) (hr : s.irqReload = false) (he : s.irqEnabled = true),
    (ppuA12 true s).irqCounter = 0 ∧ irq (ppuA12 true s) = true
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, a counted A12 rising edge when the counter is 0 or a reload was requested reloads the counter from the latch and clears the reload request; the interrupt is raised if one was pending or the latch is 0 with interrupts enabled. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_reload : Prop :=
  ∀ (s : State) (hgap : a12Gap ≤ s.lowDots) (h : s.irqCounter = 0 ∨ s.irqReload = true),
    (ppuA12 true s).irqCounter = s.irqLatch ∧ (ppuA12 true s).irqReload = false ∧
    irq (ppuA12 true s) = (s.irqPending || (s.irqLatch == 0 && s.irqEnabled))
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, a counted A12 rising edge with a non-zero counter and no reload pending decrements the counter; the interrupt is raised if one was pending or the counter reaches 0 with interrupts enabled. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_decrement : Prop :=
  ∀ (s : State) (hgap : a12Gap ≤ s.lowDots) (hc : s.irqCounter ≠ 0) (hr : s.irqReload = false),
    (ppuA12 true s).irqCounter = s.irqCounter - 1 ∧
    irq (ppuA12 true s) = (s.irqPending || (s.irqCounter - 1 == 0 && s.irqEnabled))
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, an A12 rising edge that comes too soon after the last one (A12 was low for too few dots) is ignored: counter, reload request and interrupt are unchanged. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_filter : Prop :=
  ∀ (s : State) (hgap : s.lowDots < a12Gap),
    (ppuA12 true s).irqCounter = s.irqCounter ∧ (ppuA12 true s).irqReload = s.irqReload ∧
    irq (ppuA12 true s) = irq s
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, A12 staying high changes nothing. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_high : Prop :=
  ∀ (s : State) (h : s.lowDots = 0),
    ppuA12 true s = s
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, A12 low only counts how long it has been low, up to 255. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_low : Prop :=
  ∀ (s : State),
    ppuA12 false s = { s with lowDots := if s.lowDots == 255 then 255 else s.lowDots + 1 }
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, a write to the interrupt-disable register ($E000, even) disables the scanline interrupt and clears any pending one. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_disable : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : a &&& 0xE001 = 0xE000),
    (regWrite rom s a v).irqPending = false ∧ (regWrite rom s a v).irqEnabled = false ∧
    irq (regWrite rom s a v) = false
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, with its interrupt disabled and none pending, address line A12 can never raise an interrupt. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_disabled_no_irq : Prop :=
  ∀ (s : State) (b : Bool) (he : s.irqEnabled = false) (hp : s.irqPending = false),
    irq (ppuA12 b s) = false ∧ (ppuA12 b s).irqEnabled = false
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.mmc3_line_counter_follows_sharp_revision`: On the MMC3 cartridge chip, a write to the reload register ($C001, odd) clears the counter and requests a reload. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_c001 : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (ha : a &&& 0xE001 = 0xC001),
    (regWrite rom s a v).irqCounter = 0 ∧ (regWrite rom s a v).irqReload = true
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- A12 must stay low for at least ten dots before a rising edge counts. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.filter_gap : Prop := a12Gap = 10

/-- A counted edge reloads the latch value, clears the reload request and low-dot count, and preserves pending interrupts. A zero latch raises an enabled interrupt. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_reload : Prop :=
  ∀ (s : State) (hgap : a12Gap ≤ s.lowDots)
    (h : s.irqCounter = 0 ∨ s.irqReload = true),
    ppuA12 true s = { s with
      lowDots := 0, irqCounter := s.irqLatch, irqReload := false,
      irqPending := s.irqPending || (s.irqLatch == 0 && s.irqEnabled) }

/-- A counted edge without a reload decrements the nonzero counter, clears the low-dot count and raises an enabled interrupt at zero. Pending interrupts persist. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_decrement : Prop :=
  ∀ (s : State) (hgap : a12Gap ≤ s.lowDots)
    (hc : s.irqCounter ≠ 0) (hr : s.irqReload = false),
    ppuA12 true s = { s with
      lowDots := 0, irqCounter := s.irqCounter - 1,
      irqPending := s.irqPending || (s.irqCounter - 1 == 0 && s.irqEnabled) }

/-- After fewer than 10 low dots, a high A12 dot only clears the low-dot count. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_filter : Prop :=
  ∀ (s : State) (hgap : s.lowDots < a12Gap),
    ppuA12 true s = { s with lowDots := 0 }

/-- An interrupt-enable write changes only the enable flag. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_enable : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8)
    (ha : a &&& 0xE001 = 0xE001),
    regWrite rom s a v = { s with irqEnabled := true }

/-- A latch write changes only the latch. -/
def _root_.NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_latch : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8)
    (ha : a &&& 0xE001 = 0xC000),
    regWrite rom s a v = { s with irqLatch := v }

end Nes.Cart.Mmc3

/--PRIMARY SPEC
The MMC3 cartridge chip's line counter is modelled on the Sharp revision: it counts a rise of the picture chip's address line A12 only after the line has been low for at least 10 dots, and a rise that comes sooner, or the line staying high, changes nothing. Each counted rise reloads the counter from its reload value when the counter is zero or a reload was requested, and otherwise counts down by one; a zero result raises the interrupt if it is enabled, even on a reload from zero to zero. Register writes set the reload value, request a reload, enable the interrupt, or disable it and clear any pending one; the MMC3A revision's interrupt behaviour is not modelled (Correctness README, Cartridge scope).
-/
def NesSpec.mmc3_line_counter_follows_sharp_revision : Prop :=
  NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_fires
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_reload
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_decrement
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_filter
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_high
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_low
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_disable
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_disabled_no_irq
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.T_CART_4_c001
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.filter_gap
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_reload
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_decrement
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_filter
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_enable
  ∧ NesSpec.Parts.mmc3_line_counter_follows_sharp_revision.FullState.T_CART_4_latch
