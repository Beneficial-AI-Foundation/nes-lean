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
# Sound: mixing (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Apu.Proofs
open Nes.Apu
/--SECONDARY SPEC
With every channel at its maximum level, the mixed sound output is just below 1 (exactly 591703959257554691 / 591704343376070600).
-/
def _root_.NesSpec.T_APU_2_max : Prop :=
  mix 15 15 15 15 127 = 591703959257554691 / 591704343376070600 ∧
    mix 15 15 15 15 127 ≤ 1
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/--SECONDARY SPEC
The two lookup tables the running emulator reads when it mixes hold exactly the documented lists of 16-bit mixing levels, in order: 31 levels for the two tone channels and 203 for the triangle, noise and sample channels.
-/
def _root_.NesSpec.emulator_mixing_tables_hold_documented_levels : Prop :=
  pulseTable.toList.map UInt16.toNat = pulseLevels ∧ tndTable.toList.map UInt16.toNat = tndLevels

/--SECONDARY SPEC
The emulator's mixing function never overflows: for any five channel levels, its 16-bit output is the tone-channel mixing level picked by the sum of the two tone levels plus the other channels' mixing level picked by 3 × triangle + 2 × noise + sample, capped at 65535. Each channel level is first taken modulo 16 (modulo 128 for the sample channel), and the mixing levels are those of the documented lists.
-/
def _root_.NesSpec.mixing_function_never_overflows : Prop := ∀ p1 p2 t n d : UInt8,
  (Nes.Apu.mixSample p1 p2 t n d).toNat = min 65535
    (Nes.Apu.pulseLevels.getD ((p1 &&& 15).toNat + (p2 &&& 15).toNat) 0 +
      Nes.Apu.tndLevels.getD (3 * (t &&& 15).toNat + 2 * (n &&& 15).toNat + (d &&& 127).toNat) 0)

/--SECONDARY SPEC
The sound chip's output sample is the emulator's mixing function applied to the current outputs of its five channels: the two tone channels, the triangle, the noise and the sample channel, in that order.
-/
def _root_.NesSpec.output_sample_mixes_all_five_channels : Prop := ∀ a : Nes.Apu.Apu,
  a.sample = Nes.Apu.mixSample a.p1.output a.p2.output a.tri.output a.noise.output a.dmc.output
end Nes.Apu.Proofs
