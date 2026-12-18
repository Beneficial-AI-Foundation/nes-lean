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
# Sound levels

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sound_levels_in_range`: The sound sample channel's output level is always between 0 and 127. -/
def _root_.NesSpec.Parts.sound_levels_in_range.dmc_output_bounds : Prop :=
  ∀ (d : Dmc),
    (output d).toNat ≤ 127
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.sound_levels_in_range`: For all channel levels in their ranges (tone, triangle and noise 0-15, sample 0-127), the exact documented mixing formula lies between 0 and 1. -/
def _root_.NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds : Prop :=
  ∀ {p1 p2 t n d : Nat} (h1 : p1 ≤ 15) (h2 : p2 ≤ 15) (ht : t ≤ 15) (hn : n ≤ 15) (hd : d ≤ 127),
    0 ≤ mix p1 p2 t n d ∧ mix p1 p2 t n d ≤ 1
end Nes.Apu.Proofs

/--PRIMARY SPEC
The sound chip's sample channel always outputs a level between 0 and 127. For all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel), the exact documented mixing formula lies between 0 and 1. That bound is about the exact formula, a reference the emulator does not run: the emulator mixes with 16-bit lookup tables instead.
-/
def NesSpec.sound_levels_in_range : Prop :=
  NesSpec.Parts.sound_levels_in_range.dmc_output_bounds
  ∧ NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds
