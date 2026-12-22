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
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Sound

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
/-- One part of `NesSpec.sound_levels_in_range`: For all channel levels in their ranges (tone, triangle and noise 0-15, sample 0-127), NESdev's exact mixing formula lies between 0 and 1. -/
def _root_.NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds : Prop :=
  ∀ {p1 p2 t n d : Nat} (h1 : p1 ≤ 15) (h2 : p2 ≤ 15) (ht : t ≤ 15) (hn : n ≤ 15) (hd : d ≤ 127),
    0 ≤ mix p1 p2 t n d ∧ mix p1 p2 t n d ≤ 1
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.sound_levels_in_range`: The emulator's 16-bit mixing levels for the two tone channels are within half a 16-bit step of the exact mixing formula. -/
def _root_.NesSpec.Parts.sound_levels_in_range.T_APU_2_pulseTable_err : Prop :=
  ∀ i < 31,
    pulseOut i ≤ frac (pulseLevels.getD i 0) 65535 + frac 1 131070 ∧
      frac (pulseLevels.getD i 0) 65535 ≤ pulseOut i + frac 1 131070
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.sound_levels_in_range`: The emulator's 16-bit mixing levels for the triangle, noise and sample channels are within 0.013 of the exact mixing formula, for all their levels. -/
def _root_.NesSpec.Parts.sound_levels_in_range.T_APU_2_tndTable_err : Prop :=
  ∀ {t n d : Nat} (ht : t < 16) (hn : n < 16) (hd : d < 128),
    tndOut t n d ≤ frac (tndLevels.getD (3 * t + 2 * n + d) 0) 65535 + frac 13 1000 ∧
    frac (tndLevels.getD (3 * t + 2 * n + d) 0) 65535 ≤ tndOut t n d + frac 13 1000
end Nes.Apu.Proofs

/--PRIMARY SPEC
The sound chip's sample channel always outputs a level between 0 and 127, and for all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel) the exact mixing formula on NESdev's page 'APU Mixer' lies between 0 and 1. The emulator does not run that formula: its output sample takes the current outputs of all five channels and adds the two entries they pick from its two lists of 16-bit mixing levels, capping the sum at 65535, so it saturates and never wraps. Those lists are within half a 16-bit step of the exact formula for the two tone channels and within 0.013 of it for the triangle, noise and sample channels.
-/
def NesSpec.sound_levels_in_range : Prop :=
  NesSpec.Parts.sound_levels_in_range.dmc_output_bounds
  ∧ NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds
  ∧ NesSpec.mixing_function_never_overflows
  ∧ NesSpec.output_sample_mixes_all_five_channels
  ∧ NesSpec.Parts.sound_levels_in_range.T_APU_2_pulseTable_err
  ∧ NesSpec.Parts.sound_levels_in_range.T_APU_2_tndTable_err
