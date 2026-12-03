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
# Whole console: sprite memory copy (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/--SECONDARY SPEC
A sprite-memory copy started by writing page p to $4014 runs for exactly 513 cycles (514 if started on an odd cycle), whatever the memory returns, and fills sprite memory with the 256 bytes of page p, starting at the sprite-memory address and wrapping, which ends where it started.
-/
def _root_.NesSpec.T_SYS_2_machine : Prop :=
  ∀ (src : UInt16 → UInt8) (d0 : OamDma) (p : UInt8) (odd : Bool) (oam0 : ByteArray) (a0 : UInt8),
    let L := if odd then 514 else 513
    let x0 : DmaView := ⟨d0.start p odd, oam0, a0⟩
    (∀ j < L, (DmaView.run src j x0).dma.active = true) ∧
      (DmaView.run src L x0).dma.active = false ∧
      (DmaView.run src L x0).oam =
        oamFill oam0 a0 (fun i => src (p.toUInt16 * 256 + i.toUInt16)) 256 ∧
      (DmaView.run src L x0).oamAddr = a0
end Nes.System.Proofs
