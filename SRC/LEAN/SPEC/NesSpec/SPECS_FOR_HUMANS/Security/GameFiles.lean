import Nes
import NesSpec.Model.Apu.Dmc
import NesSpec.Model.Apu.FrameCounter
import NesSpec.Model.Apu.Mixer
import NesSpec.Model.Apu.Units
import NesSpec.Model.Bus.RomImmutable
import NesSpec.Model.Cart.MMC1
import NesSpec.Model.Cpu.Conformance
import NesSpec.Model.Cpu.Decode
import NesSpec.Model.Cpu.Interrupts
import NesSpec.Model.Cpu.InterruptsHijack
import NesSpec.Model.Cpu.InterruptsLatency
import NesSpec.Model.Cpu.Refinement.Classes
import NesSpec.Model.Cpu.Refinement.Core
import NesSpec.Model.Cpu.Refinement.Prefix
import NesSpec.Model.Cpu.Stack
import NesSpec.Model.Hoare.Examples.Homebrew
import NesSpec.Model.Hoare.Logic
import NesSpec.Model.Hoare.Rules
import NesSpec.Model.Hoare.Tactics
import NesSpec.Model.Input.Controller
import NesSpec.Model.Ppu.Sprites
import NesSpec.Model.Ppu.Timing
import NesSpec.Model.System.Clock
import NesSpec.Model.System.Dma
import NesSpec.Model.System.Interrupts

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Game files

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cart
/--PRIMARY SPEC
A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected and never loaded as a game.
-/
def _root_.NesSpec.rejects_non_nes_files : Prop :=
  ∀ (b : ByteArray) (hb : 4 ≤ b.size) (bad : ¬ (b[0] = 0x4E ∧ b[1] = 0x45 ∧ b[2] = 0x53 ∧ b[3] = 0x1A)),
    parse b = none
end Nes.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.game_cannot_change_its_cartridge`: A write by the processor to the cartridge never changes the game's read-only data. -/
def _root_.NesSpec.Parts.game_cannot_change_its_cartridge.cpuWrite_rom : Prop :=
  ∀ (c : Cart) (a : UInt16) (v : UInt8) (cyc : optParam (UInt64) (0)),
    (c.cpuWrite a v cyc).rom = c.rom
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.game_cannot_change_its_cartridge`: A write by the picture chip to the cartridge never changes the game's read-only data. -/
def _root_.NesSpec.Parts.game_cannot_change_its_cartridge.ppuWrite_rom : Prop :=
  ∀ (c : Cart) (a : UInt16) (v : UInt8),
    (c.ppuWrite a v).rom = c.rom
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.game_cannot_change_its_cartridge`: No sequence of reads and writes to the cartridge changes the game's read-only data. -/
def _root_.NesSpec.Parts.game_cannot_change_its_cartridge.run_rom : Prop :=
  ∀ (c : Cart) (ops : List BusOp),
    (c.run ops).rom = c.rom
end Nes.Cart.Cart

namespace Nes.Cart.Cart
/-- One part of `NesSpec.game_cannot_change_its_cartridge`: No sequence of reads and writes to the cartridge changes which kind of cartridge chip it has. -/
def _root_.NesSpec.Parts.game_cannot_change_its_cartridge.run_kind : Prop :=
  ∀ (c : Cart) (ops : List BusOp),
    (c.run ops).st.mapper.kind = c.st.mapper.kind
end Nes.Cart.Cart

/--PRIMARY SPEC
Nothing a game does can change the game data it was loaded from or the type of its cartridge: every write by the processor or the picture chip to the cartridge leaves the read-only game data unchanged, and so does any sequence of reads and writes.
-/
def NesSpec.game_cannot_change_its_cartridge : Prop :=
  NesSpec.Parts.game_cannot_change_its_cartridge.cpuWrite_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.ppuWrite_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.run_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.run_kind
