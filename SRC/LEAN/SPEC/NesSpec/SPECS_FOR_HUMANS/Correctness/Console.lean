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
import SPEC.NesSpec.SECONDARY_SPECS.InterruptWiring

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Console

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- One part of `NesSpec.clocks_stay_in_step_and_count_frames`: If the console's clocks start in step (the picture chip at three dots per processor cycle, the sound chip in step with the processor), they stay in step after any number of cycles, and the processor cycle counter advances by exactly the number of cycles run. -/
def _root_.NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_clock : Prop :=
  ∀ (k : Nat) (n : Nes) (h : ClockInv n.clock),
    ClockInv (Nes.runCycles k n).clock ∧
    (Nes.runCycles k n).clock.cpuCycles = n.clock.cpuCycles + k.toUInt64
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- One part of `NesSpec.clocks_stay_in_step_and_count_frames`: At power-on the console's clocks are in step (all counters start at zero). -/
def _root_.NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_powerOn : Prop :=
  ∀ (cart : Nes.Cart.Cart),
    ClockInv (Nes.powerOn cart).clock
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- One part of `NesSpec.clocks_stay_in_step_and_count_frames`: From any state whose picture-chip counters are in range, running k frames advances the frame counter by exactly k, for any controller input. -/
def _root_.NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_3_frames : Prop :=
  ∀ (k : Nat) (input : Nat → UInt8 × UInt8) (n : Nes) (hv : Valid n.ppu),
    (n.runFrames k input).frame = n.frame + k.toUInt64 ∧ Valid (n.runFrames k input).ppu
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Ppu.Proofs Nes.Bus
/-- One part of `NesSpec.clocks_stay_in_step_and_count_frames`: From a state whose picture-chip counters are in range, one console clock step keeps them in range and either moves the picture chip on exactly 3 dots (counting the position as scanline × 341 + dot) with the frame counter unchanged, or ends at one of the frame's first 3 dots with the frame counter one higher. -/
def _root_.NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_dots : Prop :=
  ∀ (n : Nes) (hv : Valid n.ppu),
    Valid (Nes.stepCycle n).ppu ∧
    (((Nes.stepCycle n).ppu.scanline.toNat * 341 + (Nes.stepCycle n).ppu.dot.toNat =
        n.ppu.scanline.toNat * 341 + n.ppu.dot.toNat + 3 ∧
        (Nes.stepCycle n).frame = n.frame) ∨
      ((Nes.stepCycle n).ppu.scanline.toNat * 341 + (Nes.stepCycle n).ppu.dot.toNat ≤ 2 ∧
        (Nes.stepCycle n).frame = n.frame + 1))
end Nes.System.Proofs

namespace Nes.System.Nes
open Nes.Bus Nes.Cart
/-- One part of `NesSpec.clocks_stay_in_step_and_count_frames`: Running a frame while also producing sound runs the console exactly as running the frame without sound. -/
def _root_.NesSpec.Parts.clocks_stay_in_step_and_count_frames.runFrameAudio_fst : Prop :=
  ∀ (n : Nes) (ds : Frontend.Downsampler) (fuel : Nat),
    (n.runFrameAudio ds fuel).1 = n.runFrame fuel
end Nes.System.Nes

/--PRIMARY SPEC
The console's clocks start in step and stay in step (three picture dots per processor cycle), and the processor cycle counter counts every cycle run. From a state whose picture-chip counters are in range, each processor cycle keeps them in range and either moves the picture chip on exactly three dots within the frame or ends at one of the next frame's first three dots with the frame counter one higher; running a frame is a sequence of such cycles that stops just after the first one that changes the frame counter, or when its cycle budget runs out. From such a state, running k frames advances the frame counter by exactly k, for any controller input, and producing sound does not change how a frame runs.
-/
def NesSpec.clocks_stay_in_step_and_count_frames : Prop :=
  NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_clock
  ∧ NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_powerOn
  ∧ NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_3_frames
  ∧ NesSpec.Parts.clocks_stay_in_step_and_count_frames.runFrameAudio_fst
  ∧ NesSpec.Parts.clocks_stay_in_step_and_count_frames.T_SYS_1_dots
  ∧ NesSpec.runFrame_steps

namespace Nes.System.Proofs.SaveState
open Nes.System Nes.System.SaveState
/-- One part of `NesSpec.save_then_load_restores_state`: Saving the complete state of the console and loading it again (with the same game) gives back exactly the same state. -/
def _root_.NesSpec.Parts.save_then_load_restores_state.T_REF_3_roundtrip : Prop :=
  ∀ (n : Nes),
    Nes.deserialize n.cart.rom n.serialize = some n
end Nes.System.Proofs.SaveState

namespace Nes.System.Proofs.SaveState
open Nes.System Nes.System.SaveState
/-- One part of `NesSpec.save_then_load_restores_state`: Two console states running the same game that produce the same save file are the same state. -/
def _root_.NesSpec.Parts.save_then_load_restores_state.T_REF_3_injective : Prop :=
  ∀ {a b : Nes} (hrom : a.cart.rom = b.cart.rom) (h : a.serialize = b.serialize),
    a = b
end Nes.System.Proofs.SaveState

/--PRIMARY SPEC
Saving the console's state with the emulator's save-state functions and loading it again with the same game gives back exactly the same state, and two different states running the same game never produce the same save data. The command-line program and the players offer no saving or loading, so this is a guarantee about those library functions, not about a feature of the shipped programs.
-/
def NesSpec.save_then_load_restores_state : Prop :=
  NesSpec.Parts.save_then_load_restores_state.T_REF_3_roundtrip
  ∧ NesSpec.Parts.save_then_load_restores_state.T_REF_3_injective

namespace Nes.System.Proofs.Determinism
open Nes.System
/-- One part of `NesSpec.runs_are_determined_by_inputs`: The first k frames of a run depend only on the first k controller inputs. -/
def _root_.NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_prefix : Prop :=
  ∀ {k : Nat} {s₁ s₂ : Nat → UInt8 × UInt8} (n : Nes) (h : ∀ i < k, s₁ i = s₂ i),
    n.runFrames k s₁ = n.runFrames k s₂
end Nes.System.Proofs.Determinism

namespace Nes.System.Proofs.Determinism
open Nes.System
/-- One part of `NesSpec.runs_are_determined_by_inputs`: Running k + m frames is the same as running k frames and then m more frames from where the first run ended, with the inputs from frame k on. -/
def _root_.NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_split : Prop :=
  ∀ (s : Nat → UInt8 × UInt8) (k m : Nat) (n : Nes),
    n.runFrames (k + m) s = Nes.runFrames.go s k m (n.runFrames k s)
end Nes.System.Proofs.Determinism

namespace Nes.System.Proofs.Determinism
open Nes.System
/-- One part of `NesSpec.runs_are_determined_by_inputs`: Two input scripts that agree on their first k inputs, run from the same state, give the same frame fingerprints for the first k frames. -/
def _root_.NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_hashes : Prop :=
  ∀ (k : Nat) (n : Nes) (s₁ s₂ : List (UInt8 × UInt8)) (h : s₁.take k = s₂.take k),
    ((Nes.runScriptHashes n s₁).2).take k = ((Nes.runScriptHashes n s₂).2).take k
end Nes.System.Proofs.Determinism

namespace Nes.System.Proofs.Determinism
open Nes.System
/-- One part of `NesSpec.runs_are_determined_by_inputs`: Frame k of a run starts from the state after the first k frames, with both controllers set from input k, and is one frame run from there. -/
def _root_.NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_inputs_applied : Prop :=
  ∀ (k : Nat) (input : Nat → UInt8 × UInt8) (n : Nes),
    Nes.runFrames (k + 1) input n =
      ({ (Nes.runFrames k input n) with
          pads := (Nes.runFrames k input n).pads.setButtons (input k).1 (input k).2 }).runFrame
end Nes.System.Proofs.Determinism

namespace Nes.System.Proofs.Determinism
open Nes.System
/-- One part of `NesSpec.runs_are_determined_by_inputs`: Running an input script ends in the same console state as the frame-by-frame run whose input for frame i is the script's i-th entry, for as many frames as the script has entries. -/
def _root_.NesSpec.Parts.runs_are_determined_by_inputs.runScript_eq_runFrames : Prop :=
  ∀ {α : Type} (obs : Nes → α) (n : Nes) (s : List (UInt8 × UInt8)),
    (Nes.runScript obs n s).1 = n.runFrames s.length (fun i => s.getD i (0, 0))
end Nes.System.Proofs.Determinism

/--PRIMARY SPEC
Two runs from the same state whose first k controller inputs agree are in the same state after k frames, two input scripts that agree on their first k entries give the same frame fingerprints for the first k frames, and a run of k + m frames is the run of k frames continued for m more. Each frame of a run first sets both controllers from that frame's input and then runs one frame. Running an input script ends in the same console state as that frame-by-frame run with the script's entries as the inputs.
-/
def NesSpec.runs_are_determined_by_inputs : Prop :=
  NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_prefix
  ∧ NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_split
  ∧ NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_hashes
  ∧ NesSpec.Parts.runs_are_determined_by_inputs.T_REF_4_inputs_applied
  ∧ NesSpec.Parts.runs_are_determined_by_inputs.runScript_eq_runFrames

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- One part of `NesSpec.sprite_copy_finishes_in_513_or_514_cycles`: When the processor writes a page number below $20 to $4014 while no other memory copy is in progress, the sample channel is not playing a sample, and reset is not asserted, the processor pauses for exactly 513 cycles (514 if the write is on an odd cycle), the copy has then finished, and the clocks have advanced by exactly that many cycles; sprite memory holds the page's 256 bytes written from the sprite-memory address onward and wrapping around, and that address ends where it started. -/
def _root_.NesSpec.Parts.sprite_copy_finishes_in_513_or_514_cycles.T_SYS_2_oam_dma : Prop :=
  ∀ (n : Nes) (p : UInt8) (hp : p < 0x20) (hrst : n.resetLine = false) (hop : n.cpu.busOp = .write 0x4014 p) (hidle : n.dma.active = false) (hdmc : DmcIdle n),
    let L := if n.clock.cpuOdd then 514 else 513
    let n1 := Nes.stepCycle n
    let m := Nes.runCycles L n1
    (∀ j < L, (Nes.runCycles j n1).dma.active = true ∧ (Nes.runCycles j n1).cpu = n1.cpu) ∧
      m.dma.active = false ∧ m.cpu = n1.cpu ∧
      m.ppu.oam = oamFill n1.ppu.oam n1.ppu.oamAddr
        (fun i => (n1.cpuRead (p.toUInt16 * 256 + i.toUInt16)).2) 256 ∧
      m.ppu.oamAddr = n1.ppu.oamAddr ∧
      m.clock = ticks L n1.clock ∧ m.clock.ppuDots = n1.clock.ppuDots + 3 * L.toUInt64
end Nes.System.Proofs

namespace Nes.System.Proofs.DmaPause
open Nes.System Nes.Ppu Nes.Bus Nes.System.Proofs
/-- One part of `NesSpec.sprite_copy_finishes_in_513_or_514_cycles`: Under the same conditions, when the 513 (or 514) cycles of the copy are over, the sample channel is still not playing a sample and work memory is what it was before the pause. -/
def _root_.NesSpec.Parts.sprite_copy_finishes_in_513_or_514_cycles.oam_dma_dmc_idle_ram : Prop :=
  ∀ (n : Nes) (p : UInt8) (hp : p < 0x20) (hrst : n.resetLine = false) (hop : n.cpu.busOp = .write 0x4014 p) (hidle : n.dma.active = false) (hdmc : DmcIdle n),
    DmcIdle (Nes.runCycles (if n.clock.cpuOdd then 514 else 513) (Nes.stepCycle n)) ∧
      (Nes.runCycles (if n.clock.cpuOdd then 514 else 513) (Nes.stepCycle n)).ram =
        (Nes.stepCycle n).ram
end Nes.System.Proofs.DmaPause

/--PRIMARY SPEC
When the processor writes a page number below $20 (a page of work memory) to $4014 while no other memory copy is in progress, the sample channel is not playing a sample, and reset is not asserted, the processor pauses for exactly 513 cycles (514 if the write is on an odd cycle), the copy has then finished, the console's clocks have advanced by exactly that many cycles, the sample channel is still not playing a sample, and the pause has left work memory unchanged. Sprite memory then holds the page's 256 bytes, written from the sprite-memory address (OAMADDR) onward and wrapping around (so exactly that page when OAMADDR is 0), and the sprite-memory address ends where it started. The console's frame runner is a sequence of such clock steps.
-/
def NesSpec.sprite_copy_finishes_in_513_or_514_cycles : Prop :=
  NesSpec.Parts.sprite_copy_finishes_in_513_or_514_cycles.T_SYS_2_oam_dma
  ∧ NesSpec.Parts.sprite_copy_finishes_in_513_or_514_cycles.oam_dma_dmc_idle_ram
  ∧ NesSpec.runFrame_steps

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- One part of `NesSpec.interrupt_lines_wired_as_on_console`: The sound chip's interrupt output is on exactly when its frame sequencer or its sample channel requests an interrupt. -/
def _root_.NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_apuIrq : Prop :=
  ∀ (n : Nes),
    n.apuIrq = (n.apu.fc.irq || n.apu.dmc.irqFlag)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- One part of `NesSpec.interrupt_lines_wired_as_on_console`: In every cycle, the processor's interrupt request line is on exactly when the cartridge or the sound chip requests an interrupt, its non-maskable interrupt line is the picture chip's interrupt output, and the reset line is idle. -/
def _root_.NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_irq_wiring : Prop :=
  ∀ (n : Nes),
    (cycleLines n).irq = ((cpuPre n).1.cart.irq || (cpuPre n).1.apuIrq) ∧
    (cycleLines n).nmi = (cpuPre n).1.ppu.nmiLine ∧
    (cycleLines n).reset = false
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- One part of `NesSpec.interrupt_lines_wired_as_on_console`: In each processor cycle, the console state the processor sees has just been produced by a picture-chip dot (how many dots ran before it in that cycle is not stated). -/
def _root_.NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_dots : Prop :=
  ∀ (n : Nes),
    ∃ m : Nes, (cpuPre n).1 = m.ppuDot
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- One part of `NesSpec.interrupt_lines_wired_as_on_console`: Inside the whole console, when the picture chip raises its end-of-frame interrupt during an instruction (with the processor's interrupt detectors idle, no reset, no memory copy, constant interrupt requests and consistent memory reads), the processor starts the interrupt handler from the address stored at $FFFA, with interrupts masked, within a bounded number of cycles. -/
def _root_.NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_nmi : Prop :=
  ∀ (n : Nes) (irq : Bool) (m : Mem) (j : Nat) (hpos : n.cpu.ms.pos = 0) (hint : n.cpu.ms.intPending = false) (hh : n.cpu.ms.cpu.halted = false) (hrstp : n.cpu.ints.resetPending = false) (hprev : n.cpu.ints.nmiPrev = false) (hpend : n.cpu.ints.nmiPending = false) (hpoll : n.cpu.ints.pollNmi = false) (hpirq : n.cpu.ints.pollIrq = false) (hj : 1 ≤ j) (hrst : n.resetLine = false) (hnmi : ∀ i, i < (j - 1) + ((maxCycles - (j - 1)) + maxCycles + 7) →
      (cpuPre (Nes.runCycles i n)).1.ppu.nmiLine = decide (j ≤ i + 1)) (hirq : ∀ i, i < (j - 1) + ((maxCycles - (j - 1)) + maxCycles + 7) →
      ((cpuPre (Nes.runCycles i n)).1.cart.irq || (cpuPre (Nes.runCycles i n)).1.apuIrq) = irq) (hdma : ∀ i, i < (j - 1) + ((maxCycles - (j - 1)) + maxCycles + 7) →
      (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < (j - 1) + ((maxCycles - (j - 1)) + maxCycles + 7) →
      (Nes.runCycles i n).dmcBusy = false) (hd : ∀ i, i < (j - 1) + ((maxCycles - (j - 1)) + maxCycles + 7) → ∀ a,
      (runSched i (hjNmiFrom j fun _ => irq) n.cpu m).1.busOp = .read a →
      sysData n i = (runSched i (hjNmiFrom j fun _ => irq) n.cpu m).2.read a) (hin : ∀ k, 1 ≤ k → k < j → (runSched k (hjNmiFrom j fun _ => irq) n.cpu m).1.ms.pos ≠ 0) (hjam : ∀ k, k ≤ 2 * maxCycles + 7 →
      (runSched k (hjNmiFrom j fun _ => irq) n.cpu m).1.ms.pos = 0 →
      (runSched k (hjNmiFrom j fun _ => irq) n.cpu m).1.ms.intPending = false →
      classify (decode ((runSched k (hjNmiFrom j fun _ => irq) n.cpu m).2.read
        (runSched k (hjNmiFrom j fun _ => irq) n.cpu m).1.ms.cpu.pc)) ≠ .jam),
    ∃ d, d ≤ (maxCycles - (j - 1)) + maxCycles + 7 ∧
    (Nes.runCycles (j - 1 + d) n).cpu.ms.pos = 0 ∧
    (Nes.runCycles (j - 1 + d) n).cpu.ms.cpu.i = true ∧
    (Nes.runCycles (j - 1 + d) n).cpu.ms.cpu.pc =
      UInt16.ofLoHi ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) n.cpu m).2.read 0xFFFA)
        ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) n.cpu m).2.read 0xFFFB)
end Nes.System.Proofs

/--PRIMARY SPEC
In every cycle the processor's interrupt request is on exactly when the cartridge, the sound chip's frame sequencer or its sample channel requests one, its non-maskable interrupt is the picture chip's end-of-frame signal, and the console state it takes them from has just been produced by a picture-chip dot (how many dots ran before it in that cycle is not stated). While the reset line is off and no sprite-memory copy or sample fetch is in progress, the processor inside the whole console takes exactly the steps of the stand-alone processor model, fed with the lines and bus bytes the console presents. If the processor starts an instruction with its interrupt detectors idle, the end-of-frame signal rises during the j-th cycle of that instruction and stays on, the interrupt request stays constant, no reset, copy or sample fetch happens, every byte it reads equals what the stand-alone processor would read from a flat memory image updated by its own writes, and no stopping (JAM) instruction is fetched, then within 8 − (j − 1) + 15 cycles after cycle j − 1 it starts the handler whose address is stored at $FFFA, with interrupts masked.
-/
def NesSpec.interrupt_lines_wired_as_on_console : Prop :=
  NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_apuIrq
  ∧ NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_irq_wiring
  ∧ NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_dots
  ∧ NesSpec.T_SYS_4_cpu_projection
  ∧ NesSpec.Parts.interrupt_lines_wired_as_on_console.T_SYS_4_nmi

namespace Nes.Input.Proofs
open Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: After the game latches the controllers, the first 8 reads of a controller port return its 8 buttons one at a time, in the standard order (A, B, Select, Start, Up, Down, Left, Right). -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controller_reads_in_order : Prop :=
  ∀ (s : State) (b1 b2 : Buttons) (port : Port),
    ((latched s b1 b2).readN port 8).2 =
    (List.range 8).map fun i => Buttons.bit (match port with | .p1 => b1 | .p2 => b2) i.toUInt8
end Nes.Input.Proofs

namespace Nes.Input.Proofs
open Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: After those 8 reads, every further read of the port returns 1, as NESdev describes for the standard controller. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controller_after_8 : Prop :=
  ∀ (s : State) (b1 b2 : Buttons) (port : Port) (k : Nat),
    ((((latched s b1 b2).readN port 8).1).readN port k).2 = List.replicate k 1
end Nes.Input.Proofs

namespace Nes.Input.Proofs
open Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: While the latch signal is held on, reading a controller returns the live state of button A and changes nothing. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controller_strobe_high : Prop :=
  ∀ (s : State) (h : s.strobe = true) (port : Port),
    s.read port = (s, liveOf s port &&& 1)
end Nes.Input.Proofs

namespace Nes.System.Proofs.ControllerBus
open Nes.System Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: A console read of $4016 (or $4017) changes only the controllers, as one read of port 1 (or 2), and bit 0 of the byte read is that read's bit; a console write to $4016 is the controllers' write. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_bus : Prop :=
  ∀ (n : Nes),
    ((n.cpuRead 0x4016).1 = { n with pads := (n.pads.read .p1).1 } ∧
      (n.cpuRead 0x4016).2 &&& 1 = (n.pads.read .p1).2) ∧
    ((n.cpuRead 0x4017).1 = { n with pads := (n.pads.read .p2).1 } ∧
      (n.cpuRead 0x4017).2 &&& 1 = (n.pads.read .p2).2) ∧
    (∀ v, n.cpuWrite 0x4016 v = { n with pads := n.pads.write4016 v })
end Nes.System.Proofs.ControllerBus

namespace Nes.System.Proofs.ControllerBus
open Nes.System Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: In a console clock step whose processor cycle reads $4016 (or $4017), with no sprite-memory copy and no sample fetch in progress, the controllers advance as one read of port 1 (or 2) and bit 0 of the byte the processor receives is that read's bit. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_step : Prop :=
  ∀ (n : Nes) (port : Port), n.dma.active = false → n.dmcBusy = false →
    n.cpu.busOp = .read (match port with | .p1 => 0x4016 | .p2 => 0x4017) →
    (Nes.stepCycle n).pads = (n.pads.read port).1 ∧
      (cycleData n) &&& 1 = (n.pads.read port).2
end Nes.System.Proofs.ControllerBus

namespace Nes.System.Proofs.ControllerBus
open Nes.System Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: In a console clock step whose processor cycle writes a byte to $4016, with no sprite-memory copy and no sample fetch in progress, the controllers take that write. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_step_write : Prop :=
  ∀ (n : Nes) (v : UInt8), n.dma.active = false → n.dmcBusy = false →
    n.cpu.busOp = .write 0x4016 v → (Nes.stepCycle n).pads = n.pads.write4016 v
end Nes.System.Proofs.ControllerBus

namespace Nes.System.Proofs.ControllerBus
open Nes.System Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: A write to $4016 with bit 0 clear while the latch is already released changes nothing. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controller_writes_idle : Prop :=
  ∀ (s : State) (v : UInt8), s.strobe = false → v &&& 1 = 0 → s.write4016 v = s
end Nes.System.Proofs.ControllerBus

namespace Nes.System.Proofs.ControllerBus
open Nes.System Nes.Input
/-- One part of `NesSpec.controller_reads_return_buttons_in_order`: A write to $4016 with bit 0 clear while the latch is held releases it and loads both controllers' shift registers from their current buttons. -/
def _root_.NesSpec.Parts.controller_reads_return_buttons_in_order.controller_writes_release : Prop :=
  ∀ (s : State) (v : UInt8), s.strobe = true → v &&& 1 = 0 →
    s.write4016 v =
      { s with strobe := false, p1 := { shift := s.live1 }, p2 := { shift := s.live2 } }
end Nes.System.Proofs.ControllerBus

/--PRIMARY SPEC
Controllers are read like the standard NES controller NESdev describes: after the game latches them, eight reads return the eight buttons in the order A, B, Select, Start, Up, Down, Left, Right, and later reads return 1; while the latch is held, reads return the live A button and change nothing; releasing a held latch loads both controllers' current buttons, and a write with bit 0 clear while the latch is released changes nothing. A console read of $4016 or $4017 is one read of controller 1 or 2, whose bit is bit 0 of the byte read (the other bits are not covered), and a console write to $4016 is a controller write; the same holds inside a console clock step when no sprite-memory copy or sample fetch is in progress. The console's frame runner is a sequence of such clock steps.
-/
def NesSpec.controller_reads_return_buttons_in_order : Prop :=
  NesSpec.Parts.controller_reads_return_buttons_in_order.controller_reads_in_order
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controller_after_8
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controller_strobe_high
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_bus
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_step
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controllers_step_write
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controller_writes_idle
  ∧ NesSpec.Parts.controller_reads_return_buttons_in_order.controller_writes_release
  ∧ NesSpec.runFrame_steps

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The console's 2 KB of work memory repeats every 2 KB in the processor's address range $0000-$1FFF. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ram : Prop :=
  ∀ (a : UInt16) (h : a < 0x1800),
    decode (a + 0x800) = decode a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The picture chip's 8 registers repeat every 8 bytes in the processor's address range $2000-$3FFF. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg : Prop :=
  ∀ (k : UInt16) (h : k < 0x2000),
    decode (0x2000 + k) = decode (0x2000 + k % 8)
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The picture chip's 16 KB address space wraps around: addresses 16 KB apart reach the same place. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppu_wrap : Prop :=
  ∀ (a : UInt16),
    ppuDecode (a + 0x4000) = ppuDecode a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: In the palette area, the background-colour entry of each sprite palette ($3F10, $3F14, $3F18, $3F1C) is the same cell as the matching background palette entry 16 bytes lower. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette : Prop :=
  ∀ (a : UInt16) (h1 : 0x3F00 ≤ a) (h2 : a < 0x3FF0) (h4 : a.toNat % 4 = 0) (h16 : a.toNat % 32 < 16),
    ppuDecode (a + 0x10) = ppuDecode a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The palette addresses $3F10, $3F14, $3F18 and $3F1C reach the same cells as $3F00, $3F04, $3F08 and $3F0C. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_aliases : Prop :=
  ppuDecode 0x3F10 = ppuDecode 0x3F00 ∧ ppuDecode 0x3F14 = ppuDecode 0x3F04 ∧
    ppuDecode 0x3F18 = ppuDecode 0x3F08 ∧ ppuDecode 0x3F1C = ppuDecode 0x3F0C
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The 32 palette cells repeat every 32 bytes from $3F00 to $3FFF. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_period : Prop :=
  ∀ (a : UInt16) (h1 : 0x3F00 ≤ a) (h2 : a < 0x3FE0),
    ppuDecode (a + 0x20) = ppuDecode a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: Picture-chip addresses $3000-$3EFF reach the same background-screen memory as the addresses 4 KB lower. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_fold : Prop :=
  ∀ (a : UInt16) (h1 : 0x3000 ≤ a) (h2 : a < 0x3F00),
    ppuDecode a = ppuDecode (a - 0x1000)
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: Reducing a background-screen address to its canonical form twice gives the same result as doing it once. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_idem : Prop :=
  ∀ (m : Mirroring) (a : UInt16),
    ntCanonical m (ntCanonical m a) = ntCanonical m a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: A background-screen address and its canonical form reach the same cell of the console's video memory, for every mirroring arrangement. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable : Prop :=
  ∀ (m : Mirroring) (a : UInt16),
    ciramIndex m (ntCanonical m a) = ciramIndex m a
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: With horizontal mirroring, the top two background screens share the first 1 KB of video memory and the bottom two share the second. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_horizontal : Prop :=
  ∀ (a : UInt16),
    (ciramIndex .horizontal a).val = (a.toNat / 1024 % 4 / 2) * 0x400 + a.toNat % 1024
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: With vertical mirroring, the two left background screens share the first 1 KB of video memory and the two right screens share the second. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_vertical : Prop :=
  ∀ (a : UInt16),
    (ciramIndex .vertical a).val = (a.toNat / 1024 % 2) * 0x400 + a.toNat % 1024
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: With single-screen mirroring (low), all four background screens use the first 1 KB of video memory. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_singleLow : Prop :=
  ∀ (a : UInt16),
    (ciramIndex .singleLow a).val = a.toNat % 1024
end Nes.Bus.Proofs

namespace Nes.Bus.Proofs
open Nes Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: With single-screen mirroring (high), all four background screens use the second 1 KB of video memory. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_singleHigh : Prop :=
  ∀ (a : UInt16),
    (ciramIndex .singleHigh a).val = 0x400 + a.toNat % 1024
end Nes.Bus.Proofs

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: A processor read of $0000-$1FFF returns the work-memory cell numbered by the address mod 2048 and changes nothing, and a processor write there sets that cell. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ram_bus : Prop :=
  (∀ (a : UInt16), (ramIndex a).val = a.toNat % 2048) ∧
    ∀ (n : Nes) (a : UInt16), a < 0x2000 →
      (n.cpuRead a).1 = n ∧
      (n.cpuRead a).2 = n.ram[(ramIndex a).val]'(fin_lt_size n.ram_size _) ∧
      ∀ v, (n.cpuWrite a v).ram = n.ram.set (ramIndex a).val v (fin_lt_size n.ram_size _)
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: A processor read or write of an address in $2000-$3FFF has exactly the effect of the same read or write of $2000 plus the address mod 8. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg_bus : Prop :=
  ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
    n.cpuRead a = n.cpuRead (0x2000 + a % 8) ∧
    ∀ v, n.cpuWrite a v = n.cpuWrite (0x2000 + a % 8) v
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: A processor read of $2000-$3FFF is a picture-chip register read, and the picture chip's register reads and writes choose the register by the address mod 8 alone. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg_select : Prop :=
  (∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
    n.cpuRead a =
      (let rd := Ppu.State.read2007At n.clkCpu
          (fun a => Nes.ppuPeek n.cart n.ciram n.ciram_size a)
          (fun i => Nes.palPeek n.pal n.pal_size i)
        let (ppu, v) := n.ppu.cpuRead rd a
        ({ n with ppu }, v))) ∧
  (∀ (rd : Ppu.State → Ppu.State × UInt8) (s : Ppu.State) (a : UInt16),
    s.cpuRead rd a = match a.toNat % 8 with
      | 2 => s.readStatus
      | 4 => s.readOamData
      | 7 => rd s
      | _ => (s, s.ioLatch)) ∧
  (∀ (s : Ppu.State) (a : UInt16) (d : UInt8),
    s.cpuWrite a d =
      (let s := { s with ioLatch := d }
       match a.toNat % 8 with
       | 0 => (s.writeCtrl d, none)
       | 1 => (s.writeMask d, none)
       | 3 => (s.writeOamAddr d, none)
       | 4 => (s.writeOamData d, none)
       | 5 => (s.writeScroll d, none)
       | 6 => (s.writeAddr d, none)
       | 7 => let (s, wr) := s.writeData d; (s, some wr)
       | _ => (s, none)))
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: On the picture chip's bus, a read or write of an address 16 KB higher is the same as one of the address itself. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppu_bus_wrap : Prop :=
  ∀ (n : Nes) (a : UInt16),
    Nes.ppuPeek n.cart n.ciram n.ciram_size (a + 0x4000) =
      Nes.ppuPeek n.cart n.ciram n.ciram_size a ∧
    ∀ v, n.ppuPoke (a + 0x4000) v = n.ppuPoke a v
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: On the picture chip's bus, a read of $2000-$3EFF returns, and a write there sets, the cell of the console's 2 KB video memory that the cartridge's mirroring setting selects for that address. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_bus : Prop :=
  ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x3F00 →
    Nes.ppuPeek n.cart n.ciram n.ciram_size a =
      n.ciram[(ciramIndex n.cart.mirroring a).val]'(fin_lt_size n.ciram_size _) ∧
    ∀ v, (n.ppuPoke a v).ciram =
      n.ciram.set (ciramIndex n.cart.mirroring a).val v (fin_lt_size n.ciram_size _)
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: The palette cell of an address is the address mod 32, except that addresses whose value mod 32 is $10, $14, $18 or $1C use the cells $00, $04, $08 and $0C. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_index : Prop :=
  ∀ (a : UInt16), (paletteIndex a).val =
    if a.toNat % 4 = 0 ∧ 16 ≤ a.toNat % 32 then a.toNat % 32 - 16 else a.toNat % 32
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: A picture-chip write of $3F00-$3FFF stores the low 6 bits of the byte in that address's palette cell, and a palette read returns the palette cell of its index. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_bus : Prop :=
  (∀ (n : Nes) (a : UInt16) (v : UInt8), 0x3F00 ≤ a → a < 0x4000 →
    (n.ppuPoke a v).pal =
      n.pal.set (paletteIndex a).val (v &&& 0x3F) (fin_lt_size n.pal_size _)) ∧
  (∀ (pal : ByteArray) (h : pal.size = 32) (i : UInt8),
    Nes.palPeek pal h i = pal[(paletteIndex i.toUInt16).val]'(fin_lt_size h _))
end Nes.System.Proofs.MirroringBus

namespace Nes.System.Proofs.MirroringBus
open Nes.System Nes.Bus
/-- One part of `NesSpec.memory_map_mirrors_as_on_console`: Four-screen mirroring selects the same video-memory cell as vertical mirroring, because the emulator does not model the extra memory that four-screen cartridges carry. -/
def _root_.NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_fourScreen_as_vertical : Prop :=
  ∀ (a : UInt16), ciramIndex .fourScreen a = ciramIndex .vertical a
end Nes.System.Proofs.MirroringBus

/--PRIMARY SPEC
On the processor's and the picture chip's buses, the same memory appears again at regular distances: the 2 KB work memory every 2 KB up to $1FFF, the picture chip's 8 registers every 8 bytes from $2000 to $3FFF, the video address space every 16 KB, the palette every 32 bytes (only $3F10/$3F14/$3F18/$3F1C share the cells of $3F00/$3F04/$3F08/$3F0C), $3000-$3EFF repeats $2000-$2EFF, and the background screens according to the cartridge's horizontal, vertical or single-screen mirroring setting. Four-screen cartridges are not supported: their background screens are mapped as with vertical mirroring.
-/
def NesSpec.memory_map_mirrors_as_on_console : Prop :=
  NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ram
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppu_wrap
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_aliases
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_period
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_fold
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_idem
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_horizontal
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_vertical
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_singleLow
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ciram_singleHigh
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ram_bus
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg_bus
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppuReg_select
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_ppu_bus_wrap
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_nametable_bus
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_index
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_palette_bus
  ∧ NesSpec.Parts.memory_map_mirrors_as_on_console.T_BUS_1_fourScreen_as_vertical
