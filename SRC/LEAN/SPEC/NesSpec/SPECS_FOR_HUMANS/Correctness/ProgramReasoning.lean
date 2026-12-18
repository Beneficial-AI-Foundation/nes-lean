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
# Program reasoning

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: Program-reasoning rule (consequence): a proved program fact stays true with a stronger starting condition and a weaker final condition. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_conseq : Prop :=
  ∀ {P P' Q Q' : Assn} {e x : UInt16} (h : Triple P e x Q) (hP : ∀ s m, P' s m → P s m) (hQ : ∀ s m, Q s m → Q' s m),
    Triple P' e x Q'
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: Program-reasoning rule (frame): if code changes memory only inside a region F, any fact about memory outside F that held at the start still holds at the end. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_frame : Prop :=
  ∀ {P Q : Assn} {R : Mem → Prop} {e x : UInt16} {F : Region} (h : TripleM P e x Q F) (hR : Indep R F),
    Triple (fun s m => P s m ∧ R m) e x (fun s m => Q s m ∧ R m)
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: Program-reasoning rule (branch): a conditional branch can be verified by verifying the taken and the not-taken path separately. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_branch : Prop :=
  ∀ {P Q : Assn} {b x : UInt16} {op off : UInt8} {instr : Instr} (hb : IsBranch op instr) (hpf : PcFree P) (hcode : ∀ s m, P s m → s.pc = b → s.halted = false ∧ m.read b = op ∧ m.read (b + 1) = off) (htaken : Triple (fun s m => P s m ∧ branchCond s instr = true) (branchTarget (b + 2) off) x Q) (hnot : Triple (fun s m => P s m ∧ branchCond s instr = false) (b + 2) x Q),
    Triple P b x Q
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: Program-reasoning rule (loop with a backward branch): a loop body followed by a branch back to its start is verified from the body, the branch, a decreasing measure and the exit condition. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_loop_branch : Prop :=
  ∀ {I Q : Assn} {R : Nat → Assn} {h b : UInt16} {op off : UInt8} {instr : Instr} (μ : State → Mem → Nat) (hb : IsBranch op instr) (htgt : branchTarget (b + 2) off = h) (body : ∀ k, Triple (fun s m => I s m ∧ μ s m = k) h b (R k)) (hcode : ∀ k s m, R k s m → s.halted = false ∧ m.read b = op ∧ m.read (b + 1) = off) (hback : ∀ k s m, R k s m → branchCond s instr = true →
      I { s with pc := h } m ∧ μ { s with pc := h } m < k) (hexit : ∀ k s m, R k s m → branchCond s instr = false → Q { s with pc := b + 2 } m),
    Triple I h (b + 2) Q
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: Program-reasoning rule (one instruction): a single instruction reaches x with Q from any state where executing it lands at x with Q. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_wp_step : Prop :=
  ∀ (e x : UInt16) (Q : Assn),
    Triple (fun s m => (step s m).1.pc = x ∧ Q (step s m).1 (step s m).2.1) e x Q
end Nes.Hoare.Triple

namespace Nes.Hoare.Triple
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.program_proof_rules_are_sound`: The program-reasoning rules are sound: a proved program fact means that the processor model, started in a state satisfying the starting condition at the entry address, actually reaches the exit address with the final condition after some number of instructions. -/
def _root_.NesSpec.Parts.program_proof_rules_are_sound.Triple_sound : Prop :=
  ∀ {P Q : Assn} {e x : UInt16} (h : Triple P e x Q) {s : State} {m : Mem} (hP : P s m) (hpc : s.pc = e),
    ∃ n, (steps n s m).1.pc = x ∧ Q (steps n s m).1 (steps n s m).2.1
end Nes.Hoare.Triple

/--PRIMARY SPEC
The rules the project provides for proving facts about 6502 programs (consequence, frame, branch, loop with a backward branch, one instruction) are sound: a fact proved with them means the processor model really runs from the start condition to the stated exit address and final condition.
-/
def NesSpec.program_proof_rules_are_sound : Prop :=
  NesSpec.Parts.program_proof_rules_are_sound.Triple_conseq
  ∧ NesSpec.Parts.program_proof_rules_are_sound.Triple_frame
  ∧ NesSpec.Parts.program_proof_rules_are_sound.Triple_branch
  ∧ NesSpec.Parts.program_proof_rules_are_sound.Triple_loop_branch
  ∧ NesSpec.Parts.program_proof_rules_are_sound.Triple_wp_step
  ∧ NesSpec.Parts.program_proof_rules_are_sound.Triple_sound

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- One part of `NesSpec.example_programs_are_correct`: Example: the two-instruction program at $8000 that loads 5 and stores it reaches $8004 with 5 in memory cell $10. -/
def _root_.NesSpec.Parts.example_programs_are_correct.ex_lda_sta : Prop :=
  Triple (fun s m => s.halted = false ∧ codeAt m 0x8000 exCode) 0x8000 0x8004
    (fun _ m => m.read 0x10 = 5)
end Nes.Hoare

namespace Nes.Hoare.Examples
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.Hoare
/-- One part of `NesSpec.example_programs_are_correct`: Example: the homebrew timing routine getTVSystem, run on the processor model from its own bytes at $C5A0, entered at its counting loop after the NMI with the count one below the NTSC count ($A93), reaches its return instruction with 0 (NTSC) in A. -/
def _root_.NesSpec.Parts.example_programs_are_correct.hb_region_ntsc : Prop :=
  hb_region 0xA93 0
end Nes.Hoare.Examples

namespace Nes.Hoare.Examples
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.Hoare
/-- One part of `NesSpec.example_programs_are_correct`: Example: the homebrew timing routine getTVSystem, run on the processor model from its own bytes at $C5A0, entered at its counting loop after the NMI with the count one below the PAL count ($BCE), reaches its return instruction with 1 (PAL) in A. -/
def _root_.NesSpec.Parts.example_programs_are_correct.hb_region_pal : Prop :=
  hb_region 0xBCE 1
end Nes.Hoare.Examples

namespace Nes.Hoare.Examples
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.Hoare
/-- One part of `NesSpec.example_programs_are_correct`: Example: the homebrew timing routine getTVSystem, run on the processor model from its own bytes at $C5A0, entered at its counting loop after the NMI with the count one below the Dendy count ($C98), reaches its return instruction with 2 (Dendy) in A. -/
def _root_.NesSpec.Parts.example_programs_are_correct.hb_region_dendy : Prop :=
  hb_region 0xC98 2
end Nes.Hoare.Examples

/--PRIMARY SPEC
Example 6502 programs are proved correct on the processor model: a load-and-store program writes 5 to address $10, and a homebrew timing routine (getTVSystem from the spritecans demo), run on the processor model from its own bytes, classifies the NTSC, PAL and Dendy loop counts as 0, 1 and 2: entered at its counting loop after the NMI, with the count one below that region's count, it reaches its return instruction with that number in A. Not covered: the wait for an NMI before counting starts and the NMI itself (the processor model has no interrupts), and the return instruction, which is not run.
-/
def NesSpec.example_programs_are_correct : Prop :=
  NesSpec.Parts.example_programs_are_correct.ex_lda_sta
  ∧ NesSpec.Parts.example_programs_are_correct.hb_region_ntsc
  ∧ NesSpec.Parts.example_programs_are_correct.hb_region_pal
  ∧ NesSpec.Parts.example_programs_are_correct.hb_region_dendy
