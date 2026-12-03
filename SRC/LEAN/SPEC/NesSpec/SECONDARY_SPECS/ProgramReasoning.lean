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
# Reasoning about NES programs (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/--SECONDARY SPEC
Program-reasoning rule (loop): a loop whose invariant is kept and whose measure strictly decreases on every round reaches its exit.
-/
def _root_.NesSpec.Triple_loop : Prop :=
  ∀ {I Q : Assn} {h x : UInt16} (μ : State → Mem → Nat) (body : ∀ k, Reach (fun s m => I s m ∧ s.pc = h ∧ μ s m = k)
      (fun s m => (I s m ∧ s.pc = h ∧ μ s m < k) ∨ (s.pc = x ∧ Q s m))),
    Triple I h x Q
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/--SECONDARY SPEC
Program-reasoning rule (sequence): if code takes every state satisfying P from address e to address mid with R, and from mid to x with Q, then it takes every P-state from e to x with Q.
-/
def _root_.NesSpec.Triple_seq : Prop :=
  ∀ {P R Q : Assn} {e mid x : UInt16} (h₁ : Triple P e mid R) (h₂ : Triple R mid x Q),
    Triple P e x Q
end Nes.Hoare.Triple
