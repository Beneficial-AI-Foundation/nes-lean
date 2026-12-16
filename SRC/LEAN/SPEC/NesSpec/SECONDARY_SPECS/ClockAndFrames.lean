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
