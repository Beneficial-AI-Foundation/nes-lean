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
/-- One part of `NesSpec.sound_levels_in_range`: For all channel levels in their ranges (tone, triangle and noise 0-15, sample 0-127), the mixed sound output lies between 0 and 1. -/
def _root_.NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds : Prop :=
  ∀ {p1 p2 t n d : Nat} (h1 : p1 ≤ 15) (h2 : p2 ≤ 15) (ht : t ≤ 15) (hn : n ≤ 15) (hd : d ≤ 127),
    0 ≤ mix p1 p2 t n d ∧ mix p1 p2 t n d ≤ 1
end Nes.Apu.Proofs

/--PRIMARY SPEC
The sound output never goes out of range: the sample channel's level is always between 0 and 127, and for all channel levels in their ranges the mixed output lies between 0 and 1.
-/
def NesSpec.sound_levels_in_range : Prop :=
  NesSpec.Parts.sound_levels_in_range.dmc_output_bounds
  ∧ NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds
