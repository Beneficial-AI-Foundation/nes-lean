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
# Cartridge: MMC1 chip (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cart.Mmc1
/--SECONDARY SPEC
On the MMC1 cartridge chip, five writes with bit 7 clear, starting from an empty shift register, store the five data bits (first write = lowest bit) into the register chosen by the fifth write's address, and leave the shift register empty.
-/
def _root_.NesSpec.T_CART_3_commit_serial : Prop :=
  ∀ (s : State) (h₀ : s.shift = 0) (hc : s.count = 0) (a₁ a₂ a₃ a₄ a₅ : UInt16) (v₁ v₂ v₃ v₄ v₅ : UInt8) (h₁ : v₁ &&& 0x80 = 0) (h₂ : v₂ &&& 0x80 = 0) (h₃ : v₃ &&& 0x80 = 0) (h₄ : v₄ &&& 0x80 = 0) (h₅ : v₅ &&& 0x80 = 0),
    let s' := serialWrite (serialWrite (serialWrite (serialWrite (serialWrite s a₁ v₁) a₂ v₂)
      a₃ v₃) a₄ v₄) a₅ v₅
    getReg s' (regIdx a₅) = serialValue v₁ v₂ v₃ v₄ v₅ ∧ s'.shift = 0 ∧ s'.count = 0
end Nes.Cart.Mmc1

namespace Nes.Cart.Mmc1
/--SECONDARY SPEC
On the MMC1 cartridge chip, a write with bit 7 set empties the shift register and selects program-bank mode 3.
-/
def _root_.NesSpec.T_CART_3_reset_serial : Prop :=
  ∀ (s : State) (a : UInt16) (v : UInt8) (hv : v &&& 0x80 ≠ 0),
    (serialWrite s a v).shift = 0 ∧ (serialWrite s a v).count = 0 ∧
    prgMode (serialWrite s a v) = 3
end Nes.Cart.Mmc1
