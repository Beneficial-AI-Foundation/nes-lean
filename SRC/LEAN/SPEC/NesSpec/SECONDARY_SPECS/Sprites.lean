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
# Picture: sprites (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Ppu.Proofs.SpriteEval
open Nes.Ppu Nes.Ppu.Sprites
/--SECONDARY SPEC
Clear phase (dots 1–64): only `dot` and secondary OAM change, and secondary OAM is all `$FF`.
-/
def _root_.NesSpec.clear_phase : Prop :=
  ∀ (s : State) (hdot : s.dot = 0) (hsz : s.secOam.size = 32),
    ∀ k ≤ 64, ∃ X : ByteArray, evalFrom 0 k s = { s with dot := k.toUInt16, secOam := X } ∧
    X.size = 32 ∧ ∀ j < k / 2, getByte X j = 0xFF
end Nes.Ppu.Proofs.SpriteEval
