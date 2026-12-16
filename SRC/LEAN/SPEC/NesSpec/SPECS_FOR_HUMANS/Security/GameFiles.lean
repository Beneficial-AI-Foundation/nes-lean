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
# Game files

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cart
/--PRIMARY SPEC
A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected by the header parser and by the loader `Cart.load` that `nes run` and the players use, so it is never loaded as a game.
-/
def _root_.NesSpec.rejects_non_nes_files : Prop :=
  ∀ (b : ByteArray) (hb : 4 ≤ b.size) (bad : ¬ (b[0] = 0x4E ∧ b[1] = 0x45 ∧ b[2] = 0x53 ∧ b[3] = 0x1A)),
    parse b = none ∧ ∀ c : Cart, Cart.load b ≠ .ok c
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

namespace Nes.System
open Nes.System
/-- One part of `NesSpec.game_cannot_change_its_cartridge`: The console keeps the cartridge's read-only data and chip type through every clock step, any number of steps, a frame (with or without sound), and leaves the cartridge untouched on a warm reset or a change of controller buttons. -/
def _root_.NesSpec.Parts.game_cannot_change_its_cartridge.console_keeps_cartridge : Prop :=
  ∀ (n : Nes),
    (n.stepCycle.cart.rom = n.cart.rom ∧ n.stepCycle.cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
    (∀ k, (Nes.runCycles k n).cart.rom = n.cart.rom ∧
      (Nes.runCycles k n).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
    (∀ fuel, (n.runFrame fuel).cart.rom = n.cart.rom ∧
      (n.runFrame fuel).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
    (∀ ds fuel, (n.runFrameAudio ds fuel).1.cart = (n.runFrame fuel).cart) ∧
    n.reset.cart = n.cart ∧
    (∀ b1 b2, ({ n with pads := n.pads.setButtons b1 b2 } : Nes).cart = n.cart)
end Nes.System

/--PRIMARY SPEC
Cartridge reads and writes, individual console clock steps, any number of steps and frames with or without sound preserve the original game data and cartridge chip type. A warm reset or a change of controller buttons leaves the entire cartridge unchanged.
-/
def NesSpec.game_cannot_change_its_cartridge : Prop :=
  NesSpec.Parts.game_cannot_change_its_cartridge.cpuWrite_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.ppuWrite_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.run_rom
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.run_kind
  ∧ NesSpec.Parts.game_cannot_change_its_cartridge.console_keeps_cartridge
