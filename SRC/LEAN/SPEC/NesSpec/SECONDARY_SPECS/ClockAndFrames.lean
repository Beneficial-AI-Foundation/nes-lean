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
# Whole console: clock and frames (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/--SECONDARY SPEC
From any state whose picture-chip counters are in range, running one frame with enough cycles (at least 29781) advances the frame counter by exactly 1 and stops at the start of the next frame, with the counters still in range.
-/
def _root_.NesSpec.T_SYS_3_frame : Prop :=
  ∀ (n : Nes) (hv : Valid n.ppu) (fuel : Nat) (hfuel : Nes.frameFuel ≤ fuel),
    (n.runFrame fuel).frame = n.frame + 1 ∧ (n.runFrame fuel).ppu.scanline = 0 ∧
    (n.runFrame fuel).ppu.dot.toNat ≤ 2 ∧ Valid (n.runFrame fuel).ppu
end Nes.System.Proofs
