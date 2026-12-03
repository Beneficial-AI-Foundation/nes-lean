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
# Processor: addressing and instruction timing (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/--SECONDARY SPEC
Absolute indexed addressing computes (base + index) modulo 65536, and reports a page crossing exactly when the result lies in a different 256-byte page than the base.
-/
def _root_.NesSpec.T_CPU_5_pageCross : Prop :=
  ∀ (base : UInt16) (i : UInt8),
    (absIndexed base i).1.toNat = (base.toNat + i.toNat) % 65536 ∧
    ((absIndexed base i).2 = true ↔ (base.toNat + i.toNat) % 65536 / 256 ≠ base.toNat / 256)
end Nes.Cpu.Proofs
