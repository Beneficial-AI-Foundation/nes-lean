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

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Memory bounds

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cart.MapperState
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: For every cartridge chip, every register setting and every processor address, the place the emulator reads program data from lies inside the game's program data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.mapperState_prgOffset_lt : Prop :=
  ∀ (rom : Rom) (m : MapperState) (a : UInt16),
    (m.prgOffset rom a).val < rom.prg.size
end Nes.Cart.MapperState

namespace Nes.Cart.MapperState
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: For every cartridge chip, every register setting and every picture-chip address, the place the emulator reads graphics data from lies inside the game's graphics data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.mapperState_chrOffset_lt : Prop :=
  ∀ (rom : Rom) (m : MapperState) (a : UInt16),
    (m.chrOffset rom a).val < rom.chrLen
end Nes.Cart.MapperState

namespace Nes.Cart.Cnrom
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On CNROM cartridges, every program-data read lies inside the game's program data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.cnrom_prgOffset_lt : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16),
    (prgOffset rom s a).val < rom.prg.size
end Nes.Cart.Cnrom

namespace Nes.Cart.Cnrom
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On CNROM cartridges, every graphics-data read lies inside the game's graphics data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.cnrom_chrOffset_lt : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16),
    (chrOffset rom s a).val < rom.chrLen
end Nes.Cart.Cnrom

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On MMC3 cartridges, every program-data read lies inside the game's program data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.mmc3_prgOffset_lt : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16),
    (prgOffset rom s a).val < rom.prg.size
end Nes.Cart.Mmc3

namespace Nes.Cart.Mmc3
/-- One part of `NesSpec.cartridge_reads_stay_in_bounds`: On MMC3 cartridges, every graphics-data read lies inside the game's graphics data. -/
def _root_.NesSpec.Parts.cartridge_reads_stay_in_bounds.mmc3_chrOffset_lt : Prop :=
  ∀ (rom : Rom) (s : State) (a : UInt16),
    (chrOffset rom s a).val < rom.chrLen
end Nes.Cart.Mmc3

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

/--PRIMARY SPEC
Whatever a game writes to its cartridge's bank-switching registers, every read of program or graphics data lands inside the game's own data, for every supported cartridge type, so a game cannot make the emulator read outside the game file. On CNROM cartridges whose graphics data is a whole power-of-two number of 8 KB banks, bank selection always picks an existing bank.
-/
def NesSpec.cartridge_reads_stay_in_bounds : Prop :=
  NesSpec.Parts.cartridge_reads_stay_in_bounds.mapperState_prgOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.mapperState_chrOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.cnrom_prgOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.cnrom_chrOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.mmc3_prgOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.mmc3_chrOffset_lt
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_le
  ∧ NesSpec.Parts.cartridge_reads_stay_in_bounds.regWrite_bank_lt
