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
# Whole console: interrupt wiring (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/--SECONDARY SPEC
With the reset line off and no sprite-memory copy or sample fetch in progress, the processor inside the whole console after k cycles is the clocked processor core driven by the interrupt lines and data bytes the console presents.
-/
def _root_.NesSpec.T_SYS_4_cpu_projection : Prop :=
  ∀ (n : Nes) (k : Nat) (hrst : n.resetLine = false) (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false),
    (Nes.runCycles k n).cpu = coreRun (sysLines n) (sysData n) n.cpu k
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/--SECONDARY SPEC
If, in addition, the interrupt lines follow a given schedule and every byte the processor reads agrees with a flat memory image, the processor inside the console equals the processor-only model run on that memory, in every cycle up to k.
-/
def _root_.NesSpec.T_SYS_4_cpu_projection_mem : Prop :=
  ∀ (n : Nes) (ls : Nat → IntLines) (m : Mem) (k : Nat) (hrst : n.resetLine = false) (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false) (hl : ∀ i, i < k → sysLines n i = ls i) (hd : ∀ i, i < k → ∀ a, (runSched i ls n.cpu m).1.busOp = .read a →
      sysData n i = (runSched i ls n.cpu m).2.read a),
    ∀ i, i ≤ k → (Nes.runCycles i n).cpu = (runSched i ls n.cpu m).1
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/--SECONDARY SPEC
With no memory copy running, one console cycle advances the processor by one step, using the interrupt lines and data byte the rest of the console presents in that cycle.
-/
def _root_.NesSpec.T_SYS_4_step_cpu : Prop :=
  ∀ (n : Nes) (hdma : n.dma.active = false) (hdmc : n.dmcBusy = false),
    (Nes.stepCycle n).cpu = n.latchReset.cpu.complete (cycleLines n) (cycleData n)
end Nes.System.Proofs
