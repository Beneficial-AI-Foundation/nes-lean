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
import SPEC.NesSpec.SECONDARY_SPECS.FrameRunner
import SPEC.NesSpec.SECONDARY_SPECS.MemoryAddressing

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Processor

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every reading instruction (loads, arithmetic, bit tests, compares) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_read : Prop :=
  ∀ (s : State) (m : Mem) (h : s.halted = false) (hc : classify (decode (m.read s.pc)) = .read),
    microStep s m = step s m
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every immediate-mode instruction exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_imm : Prop :=
  ∀ (s : State) (m : Mem) (h : s.halted = false) (hc : classify (decode (m.read s.pc)) = .imm),
    microStep s m = step s m
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every instruction without an operand exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_imp : Prop :=
  ∀ (s : State) (m : Mem) (h : s.halted = false) (hc : classify (decode (m.read s.pc)) = .imp),
    microStep s m = step s m
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every store instruction exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_write : Prop :=
  ∀ (s : State) (m : Mem) (h : s.halted = false) (hc : classify (decode (m.read s.pc)) = .write),
    microStep s m = step s m
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every read-modify-write instruction (shifts, rotates, increments and decrements on memory, and the unofficial combined ones) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rmw : Prop :=
  ClassRefines .rmw
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every subroutine call (JSR), even when the call's pushes overwrite its own operand, exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jsr : Prop :=
  ClassRefines .jsr
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every subroutine return (RTS) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rts : Prop :=
  ClassRefines .rts
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every return from interrupt (RTI) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rti : Prop :=
  ClassRefines .rti
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every software interrupt (BRK) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_brk : Prop :=
  ClassRefines .brk
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every absolute jump (JMP addr) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jmpAbs : Prop :=
  ClassRefines .jmpAbs
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every indirect jump (JMP (addr)) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jmpInd : Prop :=
  ClassRefines .jmpInd
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every stack push (PHA, PHP) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_push : Prop :=
  ClassRefines .push
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every stack pull (PLA, PLP) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_pull : Prop :=
  ClassRefines .pull
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every processor-stopping (JAM) instruction exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jam : Prop :=
  ClassRefines .jam
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: The cycle-by-cycle processor model executes every conditional branch (not taken, taken to the same page, taken to another page) exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_branch : Prop :=
  ClassRefines .branch
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: From any instruction boundary of a running processor with no interrupt pending, the cycle-by-cycle processor model executes every instruction exactly like the instruction-level model: same registers, memory and cycle count. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1 : Prop :=
  T_REF_1_stmt
end Nes.Cpu.Proofs.Refinement

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: From the instruction boundary of a running processor, on flat memory with the interrupt lines idle, the clocked processor core the console runs, run for as many cycles as the cycle-by-cycle model takes for the instruction, ends at an instruction boundary with that model's registers and memory. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.core_runs_microStep : Prop :=
  ∀ (s : State) (m : Mem) (h : s.halted = false),
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).1.ms.pos = 0 ∧
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).1.ms.cpu =
      (microStep s m).1 ∧
    (Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m).2 = (microStep s m).2.1
end Nes.Cpu.Proofs.Refinement

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- One part of `NesSpec.cycle_model_matches_instruction_model`: With the reset line off and no memory copy running, the processor inside the whole console after k cycles is the clocked processor core driven by the interrupt lines and data the console presents. -/
def _root_.NesSpec.Parts.cycle_model_matches_instruction_model.T_SYS_4_cpu_projection : Prop :=
  ∀ (n : Nes) (k : Nat) (hrst : n.resetLine = false) (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false),
    (Nes.runCycles k n).cpu = coreRun (sysLines n) (sysData n) n.cpu k
end Nes.System.Proofs

/--PRIMARY SPEC
On flat memory (a plain 64 KB array; the console's cartridge and device memory are not flat memory) with the interrupt lines idle, from an instruction boundary of a running processor, the cycle-by-cycle model runs any instruction to exactly the same registers, memory and cycle count as the instruction-level model, and the clocked core the console runs, run for that many cycles, ends at an instruction boundary with the same registers and memory. This is stated for each kind of instruction (loads, arithmetic, stores, read-modify-write, conditional branches, jumps, subroutine calls and returns, BRK and RTI, stack operations, and the instructions that stop the chip) and for every instruction at once, and holds for subroutine calls even when the call's pushes overwrite their own operand. The console runs each frame as clock steps, and while the reset line is off and no sprite-memory copy or sample fetch is in progress its processor is that clocked core, fed with the interrupt lines and bus bytes the console presents.
-/
def NesSpec.cycle_model_matches_instruction_model : Prop :=
  NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_read
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_imm
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_imp
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_write
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rmw
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jsr
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rts
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_rti
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_brk
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jmpAbs
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jmpInd
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_push
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_pull
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_jam
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1_branch
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_REF_1
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.core_runs_microStep
  ∧ NesSpec.Parts.cycle_model_matches_instruction_model.T_SYS_4_cpu_projection
  ∧ NesSpec.runFrame_steps

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: LDA immediate (load). Case `"a9 c3 7a"`, `nes6502/v1/a9.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_a9_lda_imm : Prop :=
  HarteCase.Holds
    { init := { pc := 0x83AE, sp := 0xD7, a := 0x16, x := 0xD6, y := 0x09, p := 0xA2, halted := false }
      initRam := [(0x83AE, 0xA9), (0x83AF, 0xC3), (0x83B0, 0x7A)]
      final := { pc := 0x83B0, sp := 0xD7, a := 0xC3, x := 0xD6, y := 0x09, p := 0xA0, halted := false }
      finalRam := [(0x83AE, 0xA9), (0x83AF, 0xC3), (0x83B0, 0x7A)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: LDA abs,X (load, indexed). Case `"bd 48 17"`, `nes6502/v1/bd.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_bd_lda_absx : Prop :=
  HarteCase.Holds
    { init := { pc := 0x252A, sp := 0xF3, a := 0x31, x := 0x60, y := 0x5E, p := 0x26, halted := false }
      initRam := [(0x252A, 0xBD), (0x252B, 0x48), (0x252C, 0x17), (0x17A8, 0x29), (0x252D, 0x43)]
      final := { pc := 0x252D, sp := 0xF3, a := 0x29, x := 0x60, y := 0x5E, p := 0x24, halted := false }
      finalRam := [(0x17A8, 0x29), (0x252A, 0xBD), (0x252B, 0x48), (0x252C, 0x17), (0x252D, 0x43)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: STA absolute (store). Case `"8d aa 66"`, `nes6502/v1/8d.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_8d_sta_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0xC299, sp := 0x77, a := 0x10, x := 0x66, y := 0x9B, p := 0xE8, halted := false }
      initRam := [(0xC299, 0x8D), (0xC29A, 0xAA), (0xC29B, 0x66), (0xC29C, 0xD5)]
      final := { pc := 0xC29C, sp := 0x77, a := 0x10, x := 0x66, y := 0x9B, p := 0xE8, halted := false }
      finalRam := [(0x66AA, 0x10), (0xC299, 0x8D), (0xC29A, 0xAA), (0xC29B, 0x66), (0xC29C, 0xD5)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: STA (zp),Y (store, indirect indexed). Case `"91 12 c4"`, `nes6502/v1/91.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_91_sta_indy : Prop :=
  HarteCase.Holds
    { init := { pc := 0x4A1B, sp := 0xB1, a := 0x32, x := 0xCA, y := 0x5E, p := 0xE1, halted := false }
      initRam := [(0x4A1B, 0x91), (0x4A1C, 0x12), (0x4A1D, 0xC4), (0x0012, 0x1D), (0x0013, 0xA0), (0xA07B, 0x9B)]
      final := { pc := 0x4A1D, sp := 0xB1, a := 0x32, x := 0xCA, y := 0x5E, p := 0xE1, halted := false }
      finalRam := [(0x0012, 0x1D), (0x0013, 0xA0), (0x4A1B, 0x91), (0x4A1C, 0x12), (0x4A1D, 0xC4), (0xA07B, 0x32)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: ADC immediate (ALU/ADC). Case `"69 4a c2"`, `nes6502/v1/69.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_69_adc_imm : Prop :=
  HarteCase.Holds
    { init := { pc := 0x6856, sp := 0x7C, a := 0x7E, x := 0xB8, y := 0xDD, p := 0x6C, halted := false }
      initRam := [(0x6856, 0x69), (0x6857, 0x4A), (0x6858, 0xC2)]
      final := { pc := 0x6858, sp := 0x7C, a := 0xC8, x := 0xB8, y := 0xDD, p := 0xEC, halted := false }
      finalRam := [(0x6856, 0x69), (0x6857, 0x4A), (0x6858, 0xC2)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: SBC immediate (SBC). Case `"e9 20 ae"`, `nes6502/v1/e9.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_e9_sbc_imm : Prop :=
  HarteCase.Holds
    { init := { pc := 0xEA78, sp := 0xAB, a := 0x32, x := 0xA8, y := 0xB3, p := 0x6A, halted := false }
      initRam := [(0xEA78, 0xE9), (0xEA79, 0x20), (0xEA7A, 0xAE)]
      final := { pc := 0xEA7A, sp := 0xAB, a := 0x11, x := 0xA8, y := 0xB3, p := 0x29, halted := false }
      finalRam := [(0xEA78, 0xE9), (0xEA79, 0x20), (0xEA7A, 0xAE)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: AND absolute (logic). Case `"2d 13 74"`, `nes6502/v1/2d.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_2d_and_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0x57BB, sp := 0x5F, a := 0x96, x := 0x0F, y := 0x9B, p := 0xE3, halted := false }
      initRam := [(0x57BB, 0x2D), (0x57BC, 0x13), (0x57BD, 0x74), (0x7413, 0xDD), (0x57BE, 0x1A)]
      final := { pc := 0x57BE, sp := 0x5F, a := 0x94, x := 0x0F, y := 0x9B, p := 0xE1, halted := false }
      finalRam := [(0x57BB, 0x2D), (0x57BC, 0x13), (0x57BD, 0x74), (0x57BE, 0x1A), (0x7413, 0xDD)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: BIT absolute (bit test). Case `"2c 9a 9c"`, `nes6502/v1/2c.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_2c_bit_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0xF449, sp := 0xBC, a := 0xD4, x := 0x4C, y := 0xFC, p := 0x24, halted := false }
      initRam := [(0xF449, 0x2C), (0xF44A, 0x9A), (0xF44B, 0x9C), (0x9C9A, 0xC4), (0xF44C, 0x8A)]
      final := { pc := 0xF44C, sp := 0xBC, a := 0xD4, x := 0x4C, y := 0xFC, p := 0xE4, halted := false }
      finalRam := [(0x9C9A, 0xC4), (0xF449, 0x2C), (0xF44A, 0x9A), (0xF44B, 0x9C), (0xF44C, 0x8A)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: CMP immediate (compare). Case `"c9 3d ea"`, `nes6502/v1/c9.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_c9_cmp_imm : Prop :=
  HarteCase.Holds
    { init := { pc := 0xBA01, sp := 0x5D, a := 0xE5, x := 0x32, y := 0x7C, p := 0xE7, halted := false }
      initRam := [(0xBA01, 0xC9), (0xBA02, 0x3D), (0xBA03, 0xEA)]
      final := { pc := 0xBA03, sp := 0x5D, a := 0xE5, x := 0x32, y := 0x7C, p := 0xE5, halted := false }
      finalRam := [(0xBA01, 0xC9), (0xBA02, 0x3D), (0xBA03, 0xEA)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: ASL absolute (shift, RMW). Case `"0e 15 88"`, `nes6502/v1/0e.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_0e_asl_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0x69A2, sp := 0x12, a := 0x58, x := 0x67, y := 0x52, p := 0x2B, halted := false }
      initRam := [(0x69A2, 0x0E), (0x69A3, 0x15), (0x69A4, 0x88), (0x8815, 0xF0), (0x69A5, 0x23)]
      final := { pc := 0x69A5, sp := 0x12, a := 0x58, x := 0x67, y := 0x52, p := 0xA9, halted := false }
      finalRam := [(0x69A2, 0x0E), (0x69A3, 0x15), (0x69A4, 0x88), (0x69A5, 0x23), (0x8815, 0xE0)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: ROR accumulator (rotate). Case `"6a 40 0c"`, `nes6502/v1/6a.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_6a_ror_acc : Prop :=
  HarteCase.Holds
    { init := { pc := 0x6148, sp := 0x6A, a := 0x82, x := 0x70, y := 0xBC, p := 0x2C, halted := false }
      initRam := [(0x6148, 0x6A), (0x6149, 0x40), (0x614A, 0x0C)]
      final := { pc := 0x6149, sp := 0x6A, a := 0x41, x := 0x70, y := 0xBC, p := 0x2C, halted := false }
      finalRam := [(0x6148, 0x6A), (0x6149, 0x40), (0x614A, 0x0C)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: INC absolute (inc, RMW). Case `"ee c2 b7"`, `nes6502/v1/ee.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_ee_inc_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0xB5E6, sp := 0xED, a := 0x07, x := 0x12, y := 0xC9, p := 0x67, halted := false }
      initRam := [(0xB5E6, 0xEE), (0xB5E7, 0xC2), (0xB5E8, 0xB7), (0xB7C2, 0x63), (0xB5E9, 0x6A)]
      final := { pc := 0xB5E9, sp := 0xED, a := 0x07, x := 0x12, y := 0xC9, p := 0x65, halted := false }
      finalRam := [(0xB5E6, 0xEE), (0xB5E7, 0xC2), (0xB5E8, 0xB7), (0xB5E9, 0x6A), (0xB7C2, 0x64)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: DEX (dec register). Case `"ca 3c 68"`, `nes6502/v1/ca.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_ca_dex : Prop :=
  HarteCase.Holds
    { init := { pc := 0xC699, sp := 0x78, a := 0xD3, x := 0x8F, y := 0x53, p := 0x6B, halted := false }
      initRam := [(0xC699, 0xCA), (0xC69A, 0x3C), (0xC69B, 0x68)]
      final := { pc := 0xC69A, sp := 0x78, a := 0xD3, x := 0x8E, y := 0x53, p := 0xE9, halted := false }
      finalRam := [(0xC699, 0xCA), (0xC69A, 0x3C), (0xC69B, 0x68)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: BNE taken across a page (branch). Case `"d0 c6 5d"`, `nes6502/v1/d0.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_d0_bne : Prop :=
  HarteCase.Holds
    { init := { pc := 0x7711, sp := 0x58, a := 0x70, x := 0xD9, y := 0xE5, p := 0x60, halted := false }
      initRam := [(0x7711, 0xD0), (0x7712, 0xC6), (0x7713, 0x5D), (0x77D9, 0x5D), (0x76D9, 0x3C)]
      final := { pc := 0x76D9, sp := 0x58, a := 0x70, x := 0xD9, y := 0xE5, p := 0x60, halted := false }
      finalRam := [(0x76D9, 0x3C), (0x7711, 0xD0), (0x7712, 0xC6), (0x7713, 0x5D), (0x77D9, 0x5D)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: JMP absolute (jump). Case `"4c 7a 8b"`, `nes6502/v1/4c.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_4c_jmp_abs : Prop :=
  HarteCase.Holds
    { init := { pc := 0xBE13, sp := 0x9C, a := 0xE2, x := 0x5C, y := 0x52, p := 0x2C, halted := false }
      initRam := [(0xBE13, 0x4C), (0xBE14, 0x7A), (0xBE15, 0x8B), (0x8B7A, 0x6B)]
      final := { pc := 0x8B7A, sp := 0x9C, a := 0xE2, x := 0x5C, y := 0x52, p := 0x2C, halted := false }
      finalRam := [(0x8B7A, 0x6B), (0xBE13, 0x4C), (0xBE14, 0x7A), (0xBE15, 0x8B)]
      cycles := 3 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: JMP indirect (jump). Case `"6c a5 12"`, `nes6502/v1/6c.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_6c_jmp_ind : Prop :=
  HarteCase.Holds
    { init := { pc := 0xEB78, sp := 0x4D, a := 0x94, x := 0xE3, y := 0x61, p := 0xA8, halted := false }
      initRam := [(0xEB78, 0x6C), (0xEB79, 0xA5), (0xEB7A, 0x12), (0x12A5, 0x50), (0x12A6, 0x25), (0x2550, 0x68)]
      final := { pc := 0x2550, sp := 0x4D, a := 0x94, x := 0xE3, y := 0x61, p := 0xA8, halted := false }
      finalRam := [(0x12A5, 0x50), (0x12A6, 0x25), (0x2550, 0x68), (0xEB78, 0x6C), (0xEB79, 0xA5), (0xEB7A, 0x12)]
      cycles := 5 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: JSR (call). Case `"20 ab 9d"`, `nes6502/v1/20.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_20_jsr : Prop :=
  HarteCase.Holds
    { init := { pc := 0x98BF, sp := 0xEA, a := 0x85, x := 0x51, y := 0xF2, p := 0x67, halted := false }
      initRam := [(0x98BF, 0x20), (0x98C0, 0xAB), (0x98C1, 0x9D), (0x01EA, 0xC3), (0x9DAB, 0xB5)]
      final := { pc := 0x9DAB, sp := 0xE8, a := 0x85, x := 0x51, y := 0xF2, p := 0x67, halted := false }
      finalRam := [(0x01E9, 0xC1), (0x01EA, 0x98), (0x98BF, 0x20), (0x98C0, 0xAB), (0x98C1, 0x9D), (0x9DAB, 0xB5)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: RTS (return). Case `"60 8d 97"`, `nes6502/v1/60.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_60_rts : Prop :=
  HarteCase.Holds
    { init := { pc := 0xCDE1, sp := 0xF5, a := 0x50, x := 0x8A, y := 0x04, p := 0xEF, halted := false }
      initRam := [(0xCDE1, 0x60), (0xCDE2, 0x8D), (0xCDE3, 0x97), (0x01F5, 0xB8), (0x01F6, 0xC7), (0x01F7, 0xD9), (0xD9C7, 0xBC), (0xD9C8, 0x90)]
      final := { pc := 0xD9C8, sp := 0xF7, a := 0x50, x := 0x8A, y := 0x04, p := 0xEF, halted := false }
      finalRam := [(0x01F5, 0xB8), (0x01F6, 0xC7), (0x01F7, 0xD9), (0xCDE1, 0x60), (0xCDE2, 0x8D), (0xCDE3, 0x97), (0xD9C7, 0xBC), (0xD9C8, 0x90)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: PHA (stack push). Case `"48 06 3b"`, `nes6502/v1/48.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_48_pha : Prop :=
  HarteCase.Holds
    { init := { pc := 0x5FA3, sp := 0x5F, a := 0x98, x := 0xA9, y := 0x6E, p := 0xE5, halted := false }
      initRam := [(0x5FA3, 0x48), (0x5FA4, 0x06), (0x5FA5, 0x3B)]
      final := { pc := 0x5FA4, sp := 0x5E, a := 0x98, x := 0xA9, y := 0x6E, p := 0xE5, halted := false }
      finalRam := [(0x015F, 0x98), (0x5FA3, 0x48), (0x5FA4, 0x06), (0x5FA5, 0x3B)]
      cycles := 3 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: PLA (stack pull). Case `"68 34 89"`, `nes6502/v1/68.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_68_pla : Prop :=
  HarteCase.Holds
    { init := { pc := 0xE92C, sp := 0x36, a := 0x28, x := 0x50, y := 0x15, p := 0x69, halted := false }
      initRam := [(0xE92C, 0x68), (0xE92D, 0x34), (0xE92E, 0x89), (0x0136, 0x1E), (0x0137, 0x60)]
      final := { pc := 0xE92D, sp := 0x37, a := 0x60, x := 0x50, y := 0x15, p := 0x69, halted := false }
      finalRam := [(0x0136, 0x1E), (0x0137, 0x60), (0xE92C, 0x68), (0xE92D, 0x34), (0xE92E, 0x89)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: PHP (push status). Case `"08 7e 48"`, `nes6502/v1/08.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_08_php : Prop :=
  HarteCase.Holds
    { init := { pc := 0xB944, sp := 0xC8, a := 0x46, x := 0x2A, y := 0x60, p := 0xA4, halted := false }
      initRam := [(0xB944, 0x08), (0xB945, 0x7E), (0xB946, 0x48)]
      final := { pc := 0xB945, sp := 0xC7, a := 0x46, x := 0x2A, y := 0x60, p := 0xA4, halted := false }
      finalRam := [(0x01C8, 0xB4), (0xB944, 0x08), (0xB945, 0x7E), (0xB946, 0x48)]
      cycles := 3 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: PLP (pull status). Case `"28 87 5a"`, `nes6502/v1/28.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_28_plp : Prop :=
  HarteCase.Holds
    { init := { pc := 0xC561, sp := 0x3A, a := 0x1C, x := 0xC1, y := 0x4D, p := 0xE5, halted := false }
      initRam := [(0xC561, 0x28), (0xC562, 0x87), (0xC563, 0x5A), (0x013A, 0xAD), (0x013B, 0x88)]
      final := { pc := 0xC562, sp := 0x3B, a := 0x1C, x := 0xC1, y := 0x4D, p := 0xA8, halted := false }
      finalRam := [(0x013A, 0xAD), (0x013B, 0x88), (0xC561, 0x28), (0xC562, 0x87), (0xC563, 0x5A)]
      cycles := 4 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: BRK (interrupt). Case `"00 35 26"`, `nes6502/v1/00.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_00_brk : Prop :=
  HarteCase.Holds
    { init := { pc := 0xE881, sp := 0xF2, a := 0x04, x := 0x47, y := 0x38, p := 0x61, halted := false }
      initRam := [(0xE881, 0x00), (0xE882, 0x35), (0xE883, 0x26), (0xFFFE, 0x15), (0xFFFF, 0x23), (0x2315, 0xE5)]
      final := { pc := 0x2315, sp := 0xEF, a := 0x04, x := 0x47, y := 0x38, p := 0x65, halted := false }
      finalRam := [(0x01F0, 0x71), (0x01F1, 0x83), (0x01F2, 0xE8), (0x2315, 0xE5), (0xE881, 0x00), (0xE882, 0x35), (0xE883, 0x26), (0xFFFE, 0x15), (0xFFFF, 0x23)]
      cycles := 7 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: RTI (return from interrupt). Case `"40 6b a8"`, `nes6502/v1/40.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_40_rti : Prop :=
  HarteCase.Holds
    { init := { pc := 0x2BA4, sp := 0x8E, a := 0xB1, x := 0xF6, y := 0x74, p := 0xAD, halted := false }
      initRam := [(0x2BA4, 0x40), (0x2BA5, 0x6B), (0x2BA6, 0xA8), (0x018E, 0xA7), (0x018F, 0xAF), (0x0190, 0x3F), (0x0191, 0x9A), (0x9A3F, 0x26)]
      final := { pc := 0x9A3F, sp := 0x91, a := 0xB1, x := 0xF6, y := 0x74, p := 0xAF, halted := false }
      finalRam := [(0x018E, 0xA7), (0x018F, 0xAF), (0x0190, 0x3F), (0x0191, 0x9A), (0x2BA4, 0x40), (0x2BA5, 0x6B), (0x2BA6, 0xA8), (0x9A3F, 0x26)]
      cycles := 6 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: CLC (flags). Case `"18 2d db"`, `nes6502/v1/18.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_18_clc : Prop :=
  HarteCase.Holds
    { init := { pc := 0xB522, sp := 0xA9, a := 0x8A, x := 0x4B, y := 0x8F, p := 0xE0, halted := false }
      initRam := [(0xB522, 0x18), (0xB523, 0x2D), (0xB524, 0xDB)]
      final := { pc := 0xB523, sp := 0xA9, a := 0x8A, x := 0x4B, y := 0x8F, p := 0xE0, halted := false }
      finalRam := [(0xB522, 0x18), (0xB523, 0x2D), (0xB524, 0xDB)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: SEC (flags). Case `"38 b8 e1"`, `nes6502/v1/38.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_38_sec : Prop :=
  HarteCase.Holds
    { init := { pc := 0x580D, sp := 0x29, a := 0xA9, x := 0x78, y := 0xDE, p := 0x64, halted := false }
      initRam := [(0x580D, 0x38), (0x580E, 0xB8), (0x580F, 0xE1)]
      final := { pc := 0x580E, sp := 0x29, a := 0xA9, x := 0x78, y := 0xDE, p := 0x65, halted := false }
      finalRam := [(0x580D, 0x38), (0x580E, 0xB8), (0x580F, 0xE1)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: TAX (transfer). Case `"aa cf 8d"`, `nes6502/v1/aa.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_aa_tax : Prop :=
  HarteCase.Holds
    { init := { pc := 0x0248, sp := 0x70, a := 0xBF, x := 0x71, y := 0xC3, p := 0x2C, halted := false }
      initRam := [(0x0248, 0xAA), (0x0249, 0xCF), (0x024A, 0x8D)]
      final := { pc := 0x0249, sp := 0x70, a := 0xBF, x := 0xBF, y := 0xC3, p := 0xAC, halted := false }
      finalRam := [(0x0248, 0xAA), (0x0249, 0xCF), (0x024A, 0x8D)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: TXS (transfer to SP). Case `"9a 27 d7"`, `nes6502/v1/9a.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_9a_txs : Prop :=
  HarteCase.Holds
    { init := { pc := 0x1513, sp := 0xF9, a := 0x64, x := 0x59, y := 0xB9, p := 0xE0, halted := false }
      initRam := [(0x1513, 0x9A), (0x1514, 0x27), (0x1515, 0xD7)]
      final := { pc := 0x1514, sp := 0x59, a := 0x64, x := 0x59, y := 0xB9, p := 0xE0, halted := false }
      finalRam := [(0x1513, 0x9A), (0x1514, 0x27), (0x1515, 0xD7)]
      cycles := 2 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: LAX zp (unofficial load). Case `"a7 1d 86"`, `nes6502/v1/a7.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_a7_lax_zp : Prop :=
  HarteCase.Holds
    { init := { pc := 0x3DCE, sp := 0xA1, a := 0x27, x := 0xD7, y := 0x4E, p := 0xA2, halted := false }
      initRam := [(0x3DCE, 0xA7), (0x3DCF, 0x1D), (0x3DD0, 0x86), (0x001D, 0x95)]
      final := { pc := 0x3DD0, sp := 0xA1, a := 0x95, x := 0x95, y := 0x4E, p := 0xA0, halted := false }
      finalRam := [(0x001D, 0x95), (0x3DCE, 0xA7), (0x3DCF, 0x1D), (0x3DD0, 0x86)]
      cycles := 3 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: DCP zp (unofficial RMW+compare). Case `"c7 ec 4b"`, `nes6502/v1/c7.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_c7_dcp_zp : Prop :=
  HarteCase.Holds
    { init := { pc := 0xF570, sp := 0x1E, a := 0x2C, x := 0x82, y := 0x7F, p := 0x2E, halted := false }
      initRam := [(0xF570, 0xC7), (0xF571, 0xEC), (0xF572, 0x4B), (0x00EC, 0xEB)]
      final := { pc := 0xF572, sp := 0x1E, a := 0x2C, x := 0x82, y := 0x7F, p := 0x2C, halted := false }
      finalRam := [(0x00EC, 0xEA), (0xF570, 0xC7), (0xF571, 0xEC), (0xF572, 0x4B)]
      cycles := 5 }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.recorded_processor_tests_pass`: JAM (halt). Case `"02 5e c8"`, `nes6502/v1/02.json`. -/
def _root_.NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_02_jam : Prop :=
  HarteCase.Holds
    { init := { pc := 0x6D29, sp := 0x4F, a := 0x67, x := 0xEA, y := 0x1F, p := 0xE1, halted := false }
      initRam := [(0x6D29, 0x02), (0x6D2A, 0x5E), (0x6D2B, 0xC8)]
      final := { pc := 0x6D29, sp := 0x4F, a := 0x67, x := 0xEA, y := 0x1F, p := 0xE1, halted := true }
      finalRam := [(0x6D29, 0x02), (0x6D2A, 0x5E), (0x6D2B, 0xC8)]
      cycles := 3 }
end Nes.Cpu.Proofs

/--PRIMARY SPEC
31 test cases taken from the public SingleStepTests suite (nes6502 version 1, the first case of each file except for a taken, page-crossing branch), covering loads, stores, arithmetic, logic, compares, shifts, increments and decrements, a branch, jumps, calls and returns, stack operations, the software interrupt and its return, flag and transfer instructions, two unofficial instructions and a stopping instruction, give exactly the recorded registers, the recorded memory cells and the recorded cycle count in the emulator's instruction-level processor model, for every flat memory that holds the case's initial cells. Memory cells the case does not record are not checked. The cases are checked against that model only, not against the cycle-by-cycle core the console runs (see the Correctness README's open obligations).
-/
def NesSpec.recorded_processor_tests_pass : Prop :=
  NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_a9_lda_imm
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_bd_lda_absx
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_8d_sta_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_91_sta_indy
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_69_adc_imm
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_e9_sbc_imm
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_2d_and_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_2c_bit_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_c9_cmp_imm
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_0e_asl_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_6a_ror_acc
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_ee_inc_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_ca_dex
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_d0_bne
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_4c_jmp_abs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_6c_jmp_ind
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_20_jsr
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_60_rts
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_48_pha
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_68_pla
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_08_php
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_28_plp
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_00_brk
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_40_rti
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_18_clc
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_38_sec
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_aa_tax
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_9a_txs
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_a7_lax_zp
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_c7_dcp_zp
  ∧ NesSpec.Parts.recorded_processor_tests_pass.T_CPU_8_02_jam

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Addition with carry (ADC) gives the sum of the two numbers and the carry modulo 256, sets the carry flag exactly when the true sum is 256 or more, sets the overflow flag exactly when the signed sum falls outside -128..127, and sets the zero and negative flags from the result. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_1_adc : Prop :=
  ∀ (a m : UInt8) (c : Bool) (f : Flags),
    (spec.adc a m c).r.toNat = (a.toNat + m.toNat + c.toNat) % 256 ∧
    ((spec.adc a m c).c = true ↔ 256 ≤ a.toNat + m.toNat + c.toNat) ∧
    ((spec.adc a m c).v = true ↔
      ¬(-128 ≤ spec.sval a + spec.sval m + c.toNat ∧
        spec.sval a + spec.sval m + c.toNat ≤ 127)) ∧
    ((spec.nz f (spec.adc a m c).r).z = true ↔ (spec.adc a m c).r = 0) ∧
    ((spec.nz f (spec.adc a m c).r).n = true ↔ 128 ≤ (spec.adc a m c).r.toNat)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Subtraction with borrow (SBC) is addition with carry of the bit-inverted number, both in the reference model and in the fast implementation. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_1_sbc_eq_adc_compl : Prop :=
  ∀ (a m : UInt8) (c : Bool),
    spec.sbc a m c = spec.adc a (~~~m) c ∧ fast.sbc a m c = fast.adc a (~~~m) c
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Comparing a register with a number (CMP, CPX, CPY) computes the same result and carry as a subtraction without borrow; the carry is set exactly when the number is at most the register, the zero flag exactly when they are equal, and the negative flag is bit 7 of their difference. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_1_cmp : Prop :=
  ∀ (reg m : UInt8) (f : Flags),
    (spec.cmp reg m).r = (spec.sbc reg m true).r ∧
    (spec.cmp reg m).c = (spec.sbc reg m true).c ∧
    ((spec.cmp reg m).c = true ↔ m.toNat ≤ reg.toNat) ∧
    ((spec.nz f (spec.cmp reg m).r).z = true ↔ reg = m) ∧
    ((spec.nz f (spec.cmp reg m).r).n = true ↔ 128 ≤ (reg - m).toNat)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Rotating a byte left through the carry and then right again gives back the original byte and carry, in both the reference model and the fast implementation. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_ror_rol : Prop :=
  ∀ (v : UInt8) (c : Bool),
    spec.ror (spec.rol v c).r (spec.rol v c).c = ⟨v, c⟩ ∧
    fast.ror (fast.rol v c).r (fast.rol v c).c = ⟨v, c⟩
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Rotating a byte right through the carry and then left again gives back the original byte and carry, in both the reference model and the fast implementation. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_rol_ror : Prop :=
  ∀ (v : UInt8) (c : Bool),
    spec.rol (spec.ror v c).r (spec.ror v c).c = ⟨v, c⟩ ∧
    fast.rol (fast.ror v c).r (fast.ror v c).c = ⟨v, c⟩
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Shifting a byte left (ASL) doubles it modulo 256 and puts the old top bit in the carry. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_asl : Prop :=
  ∀ (v : UInt8),
    (spec.asl v).r.toNat = 2 * v.toNat % 256 ∧ (spec.asl v).c = v.toNat.testBit 7
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Shifting a byte right (LSR) halves it, rounding down, and puts the old bottom bit in the carry. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_lsr : Prop :=
  ∀ (v : UInt8),
    (spec.lsr v).r.toNat = v.toNat / 2 ∧ (spec.lsr v).c = v.toNat.testBit 0
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Rotating a byte left through the carry (ROL) doubles it, adds the old carry, keeps the result modulo 256 and puts the old top bit in the carry. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_rol : Prop :=
  ∀ (v : UInt8) (c : Bool),
    (spec.rol v c).r.toNat = (2 * v.toNat + c.toNat) % 256 ∧ (spec.rol v c).c = v.toNat.testBit 7
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.arithmetic_is_correct`: Rotating a byte right through the carry (ROR) halves it, rounding down, adds 128 when the old carry is set and puts the old bottom bit in the carry. -/
def _root_.NesSpec.Parts.arithmetic_is_correct.T_CPU_2_ror : Prop :=
  ∀ (v : UInt8) (c : Bool),
    (spec.ror v c).r.toNat = v.toNat / 2 + 128 * c.toNat ∧ (spec.ror v c).c = v.toNat.testBit 0
end Nes.Cpu.Proofs

/--PRIMARY SPEC
The reference definitions of the processor's arithmetic are right: addition with carry gives the true sum modulo 256 and sets the carry, overflow, zero and negative flags exactly as the documentation says; subtraction is addition of the inverted number; and comparisons set the flags from the difference. Shifts double or halve a byte, rotates do the same but bring the old carry into the freed bit, each puts the bit shifted out into the carry, and the two rotates undo each other.
-/
def NesSpec.arithmetic_is_correct : Prop :=
  NesSpec.Parts.arithmetic_is_correct.T_CPU_1_adc
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_1_sbc_eq_adc_compl
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_1_cmp
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_ror_rol
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_rol_ror
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_asl
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_lsr
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_rol
  ∧ NesSpec.Parts.arithmetic_is_correct.T_CPU_2_ror

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_arithmetic_matches_reference`: The fast compare used by the emulator gives exactly the same result and flags as the reference definition, for all inputs. -/
def _root_.NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_cmp : Prop :=
  ∀ (reg m : UInt8),
    fast.cmp reg m = spec.cmp reg m
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_arithmetic_matches_reference`: The fast shift and rotate operations (ASL, LSR, ROL, ROR) used by the emulator give exactly the same results as the reference definitions, for all inputs. -/
def _root_.NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_shifts : Prop :=
  (∀ v, fast.asl v = spec.asl v) ∧ (∀ v, fast.lsr v = spec.lsr v) ∧
    (∀ v c, fast.rol v c = spec.rol v c) ∧ (∀ v c, fast.ror v c = spec.ror v c)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_arithmetic_matches_reference`: The fast bit test (BIT) used by the emulator gives exactly the same result as the reference definition, for all inputs. -/
def _root_.NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_bit : Prop :=
  ∀ (a m : UInt8),
    fast.bit a m = spec.bit a m
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_arithmetic_matches_reference`: The fast increment and decrement used by the emulator give exactly the same results as the reference definitions, for all inputs. -/
def _root_.NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_incdec : Prop :=
  (∀ v, fast.inc v = spec.inc v) ∧ (∀ v, fast.dec v = spec.dec v)
end Nes.Cpu.Proofs

/--PRIMARY SPEC
The fast versions of compare, shifts, rotates, bit test, increment and decrement that the emulator runs give exactly the same results as their reference definitions, for every input. (Addition and subtraction with carry, and the zero and negative flag update, are covered by a separate spec on fast addition and subtraction.)
-/
def NesSpec.fast_arithmetic_matches_reference : Prop :=
  NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_cmp
  ∧ NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_shifts
  ∧ NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_bit
  ∧ NesSpec.Parts.fast_arithmetic_matches_reference.T_REF_2_incdec

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_add_subtract_matches_reference`: The fast addition with carry (ADC) used by the emulator gives exactly the same result, carry and overflow as the reference definition, for every pair of bytes and every carry-in. -/
def _root_.NesSpec.Parts.fast_add_subtract_matches_reference.adc : Prop :=
  ∀ (a m : UInt8) (c : Bool), fast.adc a m c = spec.adc a m c
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_add_subtract_matches_reference`: The fast subtraction with carry (SBC) used by the emulator gives exactly the same result, carry and overflow as the reference definition, for every pair of bytes and every carry-in. -/
def _root_.NesSpec.Parts.fast_add_subtract_matches_reference.sbc : Prop :=
  ∀ (a m : UInt8) (c : Bool), fast.sbc a m c = spec.sbc a m c
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_add_subtract_matches_reference`: For every status byte and result byte, the fast zero/negative update on the raw status byte, read back as flags, equals the reference zero/negative update of the flags read from that status byte. -/
def _root_.NesSpec.Parts.fast_add_subtract_matches_reference.nz : Prop :=
  ∀ (p r : UInt8), Flags.ofByte (fast.nz p r) = spec.nz (Flags.ofByte p) r
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu Nes.Cpu.Alu
/-- One part of `NesSpec.fast_add_subtract_matches_reference`: The processor's zero/negative flag update (`State.setZN`) writes exactly the status byte that the fast zero/negative update computes, for every processor state and result byte. -/
def _root_.NesSpec.Parts.fast_add_subtract_matches_reference.setZN : Prop :=
  ∀ (s : State) (r : UInt8), (s.setZN r).p = fast.nz s.p r
end Nes.Cpu.Proofs

/--PRIMARY SPEC
The fast addition and subtraction with carry that the emulator runs give exactly the same result, carry and overflow as their reference definitions for every pair of bytes and every carry-in; and the processor's zero/negative flag update writes exactly the status byte of the fast update, which sets the zero and negative flags as the reference flag update does and leaves the carry, interrupt-disable, decimal and overflow flags unchanged.
-/
def NesSpec.fast_add_subtract_matches_reference : Prop :=
  NesSpec.Parts.fast_add_subtract_matches_reference.adc
  ∧ NesSpec.Parts.fast_add_subtract_matches_reference.sbc
  ∧ NesSpec.Parts.fast_add_subtract_matches_reference.nz
  ∧ NesSpec.Parts.fast_add_subtract_matches_reference.setZN

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: Every one of the 256 possible instruction bytes decodes to an instruction: the decoder agrees with its table for every byte. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_total : Prop :=
  ∀ (op : UInt8),
    decode op = decodeFin ⟨op.toNat, UInt8.toNat_lt op⟩
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: Exactly 12 distinct instruction bytes stop the processor (the 'JAM' instructions), the same 12 as on the real chip. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_jam : Prop :=
  jamOpcodes.Nodup ∧ jamOpcodes.length = 12 ∧
    ∀ i : Fin 256, (decodeFin i).instr = .JAM ↔ i.val ∈ jamOpcodes.map UInt8.toNat
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: For every official instruction byte, the decoding table agrees with a second decoder that works from the bit pattern of the byte. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_struct : Prop :=
  ∀ op : Fin 256, (decodeFin op).official = true →
    structDecode (UInt8.ofNat op.val) = some ((decodeFin op).instr, (decodeFin op).mode)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: The bit-pattern decoder recognises exactly the official instruction bytes, and no others. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_struct_exact : Prop :=
  ∀ op : Fin 256,
    (structDecode (UInt8.ofNat op.val)).isSome = (decodeFin op).official
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: The decoding table gives the halting instruction 'JAM' for exactly the 12 bytes $02, $12, $22, $32, $42, $52, $62, $72, $92, $B2, $D2 and $F2, written out here. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_jam_bytes : Prop :=
  ∀ i : Fin 256, (decodeFin i).instr = .JAM ↔
    i.val ∈ [0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2]
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: The cycle-by-cycle program of an instruction byte contains the step that stops the processor exactly when the byte decodes to 'JAM'. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_uop : Prop :=
  ∀ op : UInt8, MicroOp.jamHalt ∈ (uops op).toList ↔ (decode op).instr = .JAM
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: One cycle of the cycle-by-cycle processor keeps its position inside the program of the current instruction. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_pos_inv : Prop :=
  ∀ (ms : MicroState) (v : UInt8),
    ms.pos.toNat ≤ (uops ms.op).size →
      (ms.complete v).pos.toNat ≤ (uops (ms.complete v).op).size
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: If one cycle stops a running cycle-by-cycle processor whose position is inside its program, the current instruction byte decodes to 'JAM'. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_jam : Prop :=
  ∀ (ms : MicroState) (v : UInt8), ms.cpu.halted = false →
    ms.pos.toNat ≤ (uops ms.op).size → (ms.complete v).cpu.halted = true →
      (decode ms.op).instr = .JAM
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_bytes_decode_as_documented`: A cycle that runs the stopping step of a 'JAM' program stops the processor. -/
def _root_.NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_does : Prop :=
  ∀ (ms : MicroState) (v : UInt8),
    ms.pos ≠ 0 → ms.curOp = .jamHalt → (ms.complete v).cpu.halted = true
end Nes.Cpu.Proofs

/--PRIMARY SPEC
Every one of the 256 instruction bytes decodes to an instruction in the emulator's own opcode table, which is the reference here (its cycle counts were checked against the SingleStepTests nes6502 test data); for the official instructions the table agrees with a second decoder that reads the bit pattern of the byte, which recognises exactly the official ones. The table gives the stopping instruction 'JAM' for exactly the 12 bytes $02, $12, $22, $32, $42, $52, $62, $72, $92, $B2, $D2 and $F2, and only their cycle-by-cycle programs contain a step that stops the processor. In the cycle-by-cycle processor each cycle keeps the position inside the current program, a cycle that runs that step stops the processor, and if one cycle stops a running processor whose position is inside its program, the current byte is one of those 12.
-/
def NesSpec.instruction_bytes_decode_as_documented : Prop :=
  NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_total
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_jam
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_struct
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_struct_exact
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_jam_bytes
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_uop
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_pos_inv
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_jam
  ∧ NesSpec.Parts.instruction_bytes_decode_as_documented.T_CPU_3_halt_does

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_cycle_counts_match_formula`: For all 256 instruction bytes, the number of clock cycles in the table equals the value given by the timing formula for that instruction and addressing mode. -/
def _root_.NesSpec.Parts.instruction_cycle_counts_match_formula.T_CPU_4_cycles : Prop :=
  ∀ op : Fin 256,
    (decodeFin op).cycles.toNat = cycleFormula (decodeFin op).instr (decodeFin op).mode
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes.Cpu
/-- One part of `NesSpec.instruction_cycle_counts_match_formula`: An instruction takes one extra cycle when its address crosses a 256-byte page exactly when it is one of the listed reading instructions with an indexed addressing mode (absolute,X; absolute,Y; or (zero page),Y). -/
def _root_.NesSpec.Parts.instruction_cycle_counts_match_formula.T_CPU_4_pageCross : Prop :=
  ∀ op : Fin 256,
    (decodeFin op).pageCross = true ↔
      ((decodeFin op).instr ∈ pageCrossReads ∧
        (decodeFin op).mode ∈ [AddrMode.absx, .absy, .indy])
end Nes.Cpu.Proofs

/--PRIMARY SPEC
For all 256 instruction bytes, the cycle count in the instruction table matches the documented formula (3 cycles for the stopping instructions, as the SingleStepTests data records), and the table marks the extra cycle for crossing a 256-byte page exactly on the reading instructions with an indexed address (absolute,X; absolute,Y; (zero page),Y).
-/
def NesSpec.instruction_cycle_counts_match_formula : Prop :=
  NesSpec.Parts.instruction_cycle_counts_match_formula.T_CPU_4_cycles
  ∧ NesSpec.Parts.instruction_cycle_counts_match_formula.T_CPU_4_pageCross

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: Zero-page indexed addressing wraps around within the first 256 bytes of memory: the address is (base + index) modulo 256. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_zp_page0 : Prop :=
  ∀ (b i : UInt8),
    (zpIndexed b i).toNat = (b.toNat + i.toNat) % 256 ∧ (zpIndexed b i).toNat < 256
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: A pointer read from the zero page takes its low byte from the given zero-page address and its high byte from the next one, wrapping from address 255 back to 0. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_zpPtr : Prop :=
  ∀ (m : Mem) (z : UInt8),
    zpPtr m z = UInt16.ofLoHi (m[z.toNat]'(by have := z.toNat_lt; omega))
    (m[(z.toNat + 1) % 256]'(by omega))
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: Absolute indexed addressing reports a page crossing exactly when base + index (without wrapping) lies in a different 256-byte page than the base. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_pageCross_unwrapped : Prop :=
  ∀ (base : UInt16) (i : UInt8),
    (absIndexed base i).2 = true ↔ (base.toNat + i.toNat) / 256 ≠ base.toNat / 256
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: The addressing modes absolute,X, absolute,Y and (zero page),Y all compute their address and page-crossing flag the same way, from the base address and the X or Y register. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_indexed : Prop :=
  ∀ (s : State) (m : Mem),
    resolve s m .absx = absIndexed (m.read16 (s.pc + 1)) s.x ∧
    resolve s m .absy = absIndexed (m.read16 (s.pc + 1)) s.y ∧
    resolve s m .indy = absIndexed (zpPtr m (m.read (s.pc + 1))) s.y
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: Executing any non-branch instruction takes the table's number of cycles, plus one when the instruction pays a page-crossing penalty and its address actually crosses a page. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_cycles : Prop :=
  ∀ (s : State) (m : Mem) (hh : s.halted = false) (hrel : (decode (m.read s.pc)).mode ≠ .rel),
    (step s m).2.2 = (decode (m.read s.pc)).cycles.toNat +
    (if (decode (m.read s.pc)).pageCross && (resolve s m (decode (m.read s.pc)).mode).2
      then 1 else 0)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: Executing a branch instruction takes the table's number of cycles, plus one if the branch is taken, plus one more if the jump lands in a different page. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_cycles_branch : Prop :=
  ∀ (s : State) (m : Mem) (hh : s.halted = false) (hrel : (decode (m.read s.pc)).mode = .rel),
    (step s m).2.2 = (decode (m.read s.pc)).cycles.toNat +
    (if branchCond s (decode (m.read s.pc)).instr then
      (if (resolve s m .rel).2 then 2 else 1) else 0)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: A NOP at the last address ($FFFF) wraps the program counter round to $0000, leaves memory unchanged and takes 2 cycles. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_pc_wrap : Prop :=
  ∀ (s : State) (m : Mem) (hh : s.halted = false) (hpc : s.pc = 0xFFFF) (hop : m.read 0xFFFF = 0xEA),
    (step s m).1.pc = 0x0000 ∧ (step s m).2.1 = m ∧ (step s m).2.2 = 2
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: A branch moves the program counter forward by the offset when it is below 128, and backward by 256 minus the offset otherwise, wrapping modulo 65536. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_branchTarget : Prop :=
  ∀ (pc : UInt16) (off : UInt8),
    (branchTarget pc off).toNat =
    if off.toNat < 128 then (pc.toNat + off.toNat) % 65536
    else (pc.toNat + off.toNat + 65280) % 65536
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: The instruction-level address resolver computes the zero-page indexed modes and the (zero page,X) pointer mode from the operand byte after the opcode with the zero-page rules, and reports no page crossing for them. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_zp : Prop :=
  ∀ (s : State) (m : Mem),
    resolve s m .zpx = (zpIndexed (m.read (s.pc + 1)) s.x, false) ∧
    resolve s m .zpy = (zpIndexed (m.read (s.pc + 1)) s.y, false) ∧
    resolve s m .indx = (zpPtr m (m.read (s.pc + 1) + s.x), false)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: For a branch, the instruction-level address resolver gives the branch target counted from the next instruction, and reports a page crossing exactly when the target lies in a different 256-byte page than the next instruction. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_rel : Prop :=
  ∀ (s : State) (m : Mem),
    (resolve s m .rel).1 = branchTarget (s.pc + 2) (m.read (s.pc + 1)) ∧
    ((resolve s m .rel).2 = true ↔
      (resolve s m .rel).1.toNat / 256 ≠ (s.pc + 2).toNat / 256)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: One instruction-level step of a running processor on a branch instruction moves the program counter to the branch target when the branch condition holds, and to the next instruction (two bytes on) otherwise. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_branch_pc : Prop :=
  ∀ (s : State) (m : Mem) (hh : s.halted = false) (hrel : (decode (m.read s.pc)).mode = .rel),
    (step s m).1.pc = if branchCond s (decode (m.read s.pc)).instr
      then branchTarget (s.pc + 2) (m.read (s.pc + 1)) else s.pc + 2
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: In the cycle-level model, the zero-page indexing steps add X or Y within page 0, and the step that reads a pointer's high byte reads it from the next zero-page address, wrapping from 255 back to 0. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_zp : Prop :=
  (∀ (ms : MicroState) (v : UInt8),
    (ms.exec .zpIndexX v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.x ∧
    (ms.exec .zpIndexY v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.y) ∧
  (∀ (ms : MicroState), ms.pos ≠ 0 → (ms.curOp = .ptrHi ∨ ms.curOp = .ptrHiY) →
    ms.busOp = .read (zpIndexed (UInt16.lo ms.addr) 1))
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: In the cycle-level model, the steps that finish an absolute,X, absolute,Y or (zero page),Y address compute the address and the page-crossing flag exactly as absolute indexed addressing does. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_abs : Prop :=
  ∀ (ms : MicroState) (v : UInt8),
    ((ms.exec .fetchHiX v).addr, (ms.exec .fetchHiX v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.x ∧
    ((ms.exec .fetchHiY v).addr, (ms.exec .fetchHiY v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y ∧
    ((ms.exec .ptrHiY v).addr, (ms.exec .ptrHiY v).crossed) =
      absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.addresses_and_cycle_counts_as_documented`: In the cycle-level model, every branch instruction runs three steps: the first reads the offset, moves the program counter on and computes the target and whether it is on another page; the second is skipped unless the branch is taken and sets the low byte of the program counter; the third is skipped unless the branch is taken to another page and sets the whole target. -/
def _root_.NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_branch : Prop :=
  (∀ op : UInt8, (decode op).mode = .rel → uops op = #[.branchFetch, .branchTaken, .branchFixup]) ∧
  (∀ (ms : MicroState) (v : UInt8),
    (ms.exec .branchFetch v).cpu.pc = ms.cpu.pc + 1 ∧
    (ms.exec .branchFetch v).addr = branchTarget (ms.exec .branchFetch v).cpu.pc v ∧
    ((ms.exec .branchFetch v).crossed = true ↔
      (ms.exec .branchFetch v).addr.toNat / 256 ≠ (ms.exec .branchFetch v).cpu.pc.toNat / 256)) ∧
  (∀ (ms : MicroState),
    ms.skips .branchTaken = !branchCond ms.cpu (decode ms.op).instr ∧
    ms.skips .branchFixup = !(branchCond ms.cpu (decode ms.op).instr && ms.crossed)) ∧
  (∀ (ms : MicroState) (v : UInt8),
    (ms.exec .branchTaken v).cpu.pc = UInt16.ofLoHi (UInt16.lo ms.addr) (UInt16.hi ms.cpu.pc) ∧
    (ms.exec .branchFixup v).cpu.pc = ms.addr)
end Nes.Cpu.Proofs

/--PRIMARY SPEC
Addresses are computed as on the real chip: zero-page addresses and pointers wrap within the first 256 bytes, indexed addresses report page crossings correctly, branches jump forward or backward by their offset, and the program counter wraps from $FFFF to $0000. The instruction-level model's address resolver uses these rules for every indexed mode and for branches, and one instruction step leaves a branch at its target when taken and at the next instruction otherwise; the cycle-level model's indexing, pointer and branch steps compute the same addresses and page-crossing flags. In the instruction-level model, executing an instruction takes the table's cycle count plus the documented extra cycles for page crossings and taken branches; in the cycle-level model a branch's second step is skipped unless the branch is taken, and its third unless it is taken to another page.
-/
def NesSpec.addresses_and_cycle_counts_as_documented : Prop :=
  NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_zp_page0
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_zpPtr
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_pageCross_unwrapped
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_indexed
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_cycles
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_cycles_branch
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_pc_wrap
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_branchTarget
  ∧ NesSpec.T_CPU_5_pageCross
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_zp
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_resolve_rel
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_step_branch_pc
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_zp
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_abs
  ∧ NesSpec.Parts.addresses_and_cycle_counts_as_documented.T_CPU_5_micro_branch

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.stack_pull_returns_pushed_byte`: Pushing a byte onto the stack and pulling it again gives back the same byte and the same processor state; the push writes only the current stack cell and leaves every other memory cell unchanged. -/
def _root_.NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pull_push : Prop :=
  ∀ (s : State) (m : Mem) (v : UInt8),
    pull (push s m v).1 (push s m v).2 = (s, v) ∧
    (push s m v).2 = m.write (stackAddr s.sp) v ∧
    (∀ a, a ≠ stackAddr s.sp → (push s m v).2.read a = m.read a)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.stack_pull_returns_pushed_byte`: PHA followed by PLA leaves the processor as it was, except that the program counter moves past both instructions and the zero and negative flags are set from the accumulator; the accumulator is left in the stack cell, and the pair takes 7 cycles. This assumes the PLA instruction is not stored in the stack cell that PHA writes. -/
def _root_.NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pha_pla : Prop :=
  ∀ (s : State) (m : Mem) (hh : s.halted = false) (h1 : m.read s.pc = 0x48) (h2 : m.read (s.pc + 1) = 0x68) (hc : s.pc + 1 ≠ stackAddr s.sp),
    let r1 := step s m
    let r2 := step r1.1 r1.2.1
    r2.1 = ({ s with pc := s.pc + 2 }).setZN s.a ∧ r2.1.a = s.a ∧ r2.1.sp = s.sp ∧
    r2.2.1 = m.write (stackAddr s.sp) s.a ∧ r1.2.2 + r2.2.2 = 7
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu
/-- One part of `NesSpec.stack_pull_returns_pushed_byte`: On the clocked core the console runs, with flat memory and the interrupt lines idle, PHA followed by PLA from an instruction boundary (no interrupt sequence requested, no RESET request, no NMI edge latched) takes 7 cycles and ends at the next boundary with no interrupt requested, the processor as after the two instructions (program counter past both, zero and negative flags set from the accumulator) and the accumulator written to the stack cell. This assumes the PLA instruction is not stored in that stack cell. -/
def _root_.NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pha_pla_core : Prop :=
  ∀ (c : Core) (m : Mem), c.ms.pos = 0 → c.ms.intPending = false → c.ms.cpu.halted = false →
    m.read c.ms.cpu.pc = 0x48 → m.read (c.ms.cpu.pc + 1) = 0x68 →
    c.ms.cpu.pc + 1 ≠ stackAddr c.ms.cpu.sp →
    c.ints.resetPending = false → c.ints.nmiPending = false →
    (Core.runCycles 7 c Core.idle m).1.ms.pos = 0 ∧
    (Core.runCycles 7 c Core.idle m).1.ms.intPending = false ∧
    (Core.runCycles 7 c Core.idle m).1.ms.cpu =
      ({ c.ms.cpu with pc := c.ms.cpu.pc + 2 }).setZN c.ms.cpu.a ∧
    (Core.runCycles 7 c Core.idle m).2 = m.write (stackAddr c.ms.cpu.sp) c.ms.cpu.a
end Nes.Cpu.Proofs

/--PRIMARY SPEC
Pushing a byte on the stack and pulling it again gives back the byte and the processor state, and changes only that stack cell. PHA followed by PLA restores the processor apart from moving past both instructions and setting the zero and negative flags, in 7 cycles (provided the PLA instruction itself is not stored in the stack cell written). The clocked core the console runs does the same in 7 cycles on flat memory with the interrupt lines idle, from an instruction boundary with no interrupt pending, and ends at the next instruction boundary with no interrupt requested.
-/
def NesSpec.stack_pull_returns_pushed_byte : Prop :=
  NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pull_push
  ∧ NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pha_pla
  ∧ NesSpec.Parts.stack_pull_returns_pushed_byte.T_CPU_6_pha_pla_core
