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
import SPEC.NesSpec.Model.Ppu.Run
import SPEC.NesSpec.Model.Ppu.Sprites
import SPEC.NesSpec.Model.Ppu.Dots
import SPEC.NesSpec.Model.Ppu.Timing
import SPEC.NesSpec.Model.System.Clock
import SPEC.NesSpec.Model.System.Dma
import SPEC.NesSpec.Model.System.Interrupts
import SPEC.NesSpec.SECONDARY_SPECS.FrameRunner
import SPEC.NesSpec.SECONDARY_SPECS.InterruptWiring

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Picture

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: A picture frame starting at the top-left on an even frame, or with rendering off, lasts exactly 89342 picture-chip dots, and the next frame is odd. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_dots : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 0) (h : s.frameOdd = false ∨ s.renderLatch = false),
    (ticks 89342 s).dot = 0 ∧ (ticks 89342 s).scanline = 0 ∧
    (ticks 89342 s).frameOdd = !s.frameOdd
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: An odd frame with rendering on lasts 89341 dots: one idle dot is skipped, as NESdev documents for the NTSC chip. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_odd_frame : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 0) (ho : s.frameOdd = true) (hr : s.renderLatch = true),
    (ticks 89341 s).dot = 0 ∧ (ticks 89341 s).scanline = 0 ∧ (ticks 89341 s).frameOdd = false
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: A frame of 89342 picture-chip dots is 29780 2/3 processor cycles. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_cpu_cycles : Prop :=
  cpuCyclesPerFrame = 29780 + 2 / 3 ∧ 3 * 29780 + 2 = dotsPerFrame ∧ dotsPerFrame = 89342
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: The emulated NTSC frame rate with rendering on is between 60.0988 and 60.0989 frames per second. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_rate : Prop :=
  (60.0988 : Rat) < frameRate ∧ frameRate < (60.0989 : Rat)
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: On scanline 241, dot 1, the picture chip sets its end-of-frame (vertical blank) flag and marks the frame as ready, unless a status read just before suppressed it. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_set : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 241) (hs : s.suppressVbl = false),
    (tick s).scanline = 241 ∧ (tick s).dot = 1 ∧ (tick s).vblank = true ∧
    (tick s).frameReady = true
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: On scanline 261, dot 1, the picture chip clears the end-of-frame flag, the sprite-0 hit flag and the sprite overflow flag. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_clear : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 261),
    (tick s).scanline = 261 ∧ (tick s).dot = 1 ∧ (tick s).vblank = false ∧
    (tick s).spr0Hit = false ∧ (tick s).sprOverflow = false
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: Run dot by dot as the console runs the picture chip, a frame starting at the top-left on an even frame, or with rendering off, lasts exactly 89342 dots, and the next frame is odd. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_dots_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 0 → (s.frameOdd = false ∨ s.rendering = false) →
    (dots rd pr 89342 s).dot = 0 ∧ (dots rd pr 89342 s).scanline = 0 ∧
    (dots rd pr 89342 s).frameOdd = !s.frameOdd
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: Run dot by dot as the console runs the picture chip, an odd frame with rendering on lasts 89341 dots, and the next frame is even. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_odd_frame_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 0 → s.frameOdd = true → s.rendering = true →
    (dots rd pr 89341 s).dot = 0 ∧ (dots rd pr 89341 s).scanline = 0 ∧
    (dots rd pr 89341 s).frameOdd = false
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: The picture-chip dot the console runs, from line 241, dot 0, without a suppressing status read, reaches dot 1, sets the end-of-frame flag, marks the frame ready and sets the interrupt output to whether the game enabled it. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_set_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 241 → s.suppressVbl = false →
    (Nes.Ppu.dot rd pr s).scanline = 241 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
    (Nes.Ppu.dot rd pr s).vblank = true ∧ (Nes.Ppu.dot rd pr s).frameReady = true ∧
    (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frames_have_console_timing`: The picture-chip dot the console runs, from line 261, dot 0, reaches dot 1 and clears the end-of-frame flag, the sprite-0 hit flag, the sprite overflow flag and the interrupt output. -/
def _root_.NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_clear_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 261 →
    (Nes.Ppu.dot rd pr s).scanline = 261 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
    (Nes.Ppu.dot rd pr s).vblank = false ∧ (Nes.Ppu.dot rd pr s).spr0Hit = false ∧
    (Nes.Ppu.dot rd pr s).sprOverflow = false ∧ (Nes.Ppu.dot rd pr s).nmiLine = false
end Nes.Ppu.Proofs

/--PRIMARY SPEC
A picture-chip frame lasts 89342 dots, or 89341 on odd frames with rendering on (the skipped dot NESdev documents for the NTSC chip), both for the dots the console runs, with no processor access during the frame, and for the chip's timing step alone; at three dots per processor cycle that is 29780 2/3 processor cycles and about 60.0988 frames per second, computed, not measured. The end-of-frame flag is set at line 241, dot 1, unless a status read one dot before suppressed it, and cleared with the sprite flags at line 261, dot 1. On the dot the console runs, the interrupt output is set with the flag if the game enabled it and cleared with it.
-/
def NesSpec.frames_have_console_timing : Prop :=
  NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_dots
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_odd_frame
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_cpu_cycles
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_rate
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_set
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_clear
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_frame_dots_dot
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_odd_frame_dot
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_set_dot
  ∧ NesSpec.Parts.frames_have_console_timing.T_PPU_1_vblank_clear_dot

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: Reading video memory below the palette through $2007 returns the previously buffered byte and refills the buffer with the byte at the current address. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_buffered : Prop :=
  ∀ (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (h : s.v &&& 0x3FFF < 0x3F00),
    (read2007 rd palRd s).2 = s.readBuffer ∧
    (read2007 rd palRd s).1.readBuffer = rd (s.v &&& 0x3FFF)
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: Reading a palette entry through $2007 returns it immediately (6 bits, with the top 2 bits from the data bus) and fills the buffer with the video memory 'underneath' the palette. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_palette : Prop :=
  ∀ (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (h : 0x3F00 ≤ s.v &&& 0x3FFF),
    (read2007 rd palRd s).2 =
      (palRd (Nes.Bus.paletteIndex (s.v &&& 0x3FFF)).val.toUInt8 &&& 0x3F) |||
        (s.ioLatch &&& 0xC0) ∧
    (read2007 rd palRd s).1.readBuffer = rd ((s.v &&& 0x3FFF) - 0x1000)
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: Every read through $2007 moves the video address on by 1, or by 32 when the control register selects that, and changes nothing else in the control register. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_increment : Prop :=
  ∀ (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State),
    (read2007 rd palRd s).1.v =
      (s.v + (if s.ctrl &&& 0x04 != 0 then 32 else 1)) &&& 0x7FFF ∧
    (read2007 rd palRd s).1.ctrl = s.ctrl
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: Two reads through $2007 from below the palette return first the old buffer, then the byte at the original address. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_two_reads : Prop :=
  ∀ (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (h₁ : s.v &&& 0x3FFF < 0x3F00) (h₂ : s.incAddr.v &&& 0x3FFF < 0x3F00),
    let (s₁, r₁) := read2007 rd palRd s
    let (_, r₂) := read2007 rd palRd s₁
    [r₁, r₂] = [s.readBuffer, rd (s.v &&& 0x3FFF)]
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: A $2007 read that does not immediately follow another one behaves like the basic buffered read, and remembers the time and the previous buffer. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_settled : Prop :=
  ∀ (now : UInt64) (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (h : ¬(now = s.lastRead2007 + 1 ∧ s.vramAddr < 0x3F00)),
    read2007At now rd palRd s =
    ({ (read2007 rd palRd s).1 with prevBuffer := s.readBuffer, lastRead2007 := now },
      (read2007 rd palRd s).2)
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: Two $2007 reads below the palette on consecutive processor cycles return the older buffered byte for the second read, the result blargg's test ROM `double_2007_read` accepts, while the buffer refill and the address increment happen as usual. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_back_to_back : Prop :=
  ∀ (now : UInt64) (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (h₁ : now = s.lastRead2007 + 1) (h₂ : s.vramAddr < 0x3F00),
    (read2007At now rd palRd s).2 = s.prevBuffer ∧
    (read2007At now rd palRd s).1.readBuffer = (read2007 rd palRd s).1.readBuffer ∧
    (read2007At now rd palRd s).1.v = (read2007 rd palRd s).1.v
end Nes.Ppu.Proofs

namespace Nes.System.Proofs.DataBus
open Nes.System
/-- One part of `NesSpec.video_memory_reads_behave_as_on_chip`: A console read of $2007 or one of its mirrors goes to the picture chip's buffered read at the current processor cycle, reading the console's video memory and palette, and changes nothing else in the console. -/
def _root_.NesSpec.Parts.video_memory_reads_behave_as_on_chip.nes_cpuRead_2007 : Prop :=
  ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 → a &&& 7 = 7 →
    n.cpuRead a =
      ({ n with ppu := (Nes.Ppu.State.read2007At n.clkCpu
          (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
          (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).1 },
        (Nes.Ppu.State.read2007At n.clkCpu
          (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
          (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).2)
end Nes.System.Proofs.DataBus

/--PRIMARY SPEC
A processor read of $2007 (or a mirror) goes to the picture chip's buffered read at the current processor cycle, and the console runs each frame as clock steps and, outside memory copies, gives the processor the byte on the bus. Below the palette that read returns the previously buffered byte and refills the buffer, a palette read returns at once (top two bits from the data bus) and refills the buffer from the memory underneath, the address advances by 1 or 32, and a second read below the palette on the very next processor cycle returns the buffer from before the previous refill. Not modelled: while the picture is being drawn, the real chip moves the address on by one tile across and one line down instead of by 1 or 32; and in greyscale mode it masks the colour a palette read returns.
-/
def NesSpec.video_memory_reads_behave_as_on_chip : Prop :=
  NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_buffered
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_palette
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_increment
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_two_reads
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_settled
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.T_PPU_7_back_to_back
  ∧ NesSpec.Parts.video_memory_reads_behave_as_on_chip.nes_cpuRead_2007
  ∧ NesSpec.T_SYS_4_step_cpu
  ∧ NesSpec.runFrame_steps

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: When the end-of-frame period starts, the picture chip's interrupt output turns on exactly when the game has enabled it. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_nmi_at_vblank : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 241) (hs : s.suppressVbl = false),
    (tick s).nmiLine = s.nmiEnable ∧ (tick s).vblank = true
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: During the end-of-frame period, disabling and then re-enabling the interrupt in the control register produces a new interrupt (off, then on). -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_toggle : Prop :=
  ∀ (s : State) (d₀ d₁ : UInt8) (hv : s.vblank = true) (h₀ : (d₀ &&& 0x80 != 0) = false) (h₁ : (d₁ &&& 0x80 != 0) = true),
    (s.writeCtrl d₀).nmiLine = false ∧ ((s.writeCtrl d₀).writeCtrl d₁).nmiLine = true
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: A processor write to $2000 that enables the end-of-frame interrupt while the end-of-frame flag is set turns the interrupt output on immediately. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_retrigger_cpuWrite : Prop :=
  ∀ (s : State) (d : UInt8) (hv : s.vblank = true) (hd : (d &&& 0x80 != 0) = true),
    (s.cpuWrite 0x2000 d).1.nmiLine = true
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: Reading the status register one dot before the end-of-frame period starts suppresses that frame's end-of-frame flag and interrupt, until the flag would be cleared again. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_suppress : Prop :=
  ∀ (s : State) (hd : s.dot = 0) (hl : s.scanline = 241),
    ∀ k, k ≤ 6821 →
    (ticks k (s.readStatus).1).vblank = false ∧ (ticks k (s.readStatus).1).nmiLine = false
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: On the picture-chip dot the console runs, when the end-of-frame period starts the interrupt output turns on exactly when the game has enabled it, and the end-of-frame flag is set. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_nmi_at_vblank_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 241 → s.suppressVbl = false →
    (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable ∧ (Nes.Ppu.dot rd pr s).vblank = true
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: Reading the status register one dot before the end-of-frame period starts keeps the end-of-frame flag clear and the interrupt output off for every one of the next 6821 dots the console runs, through line 261, dot 1, where the flag is cleared again. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_suppress_dot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
    s.dot = 0 → s.scanline = 241 → ∀ k, k ≤ 6821 →
    (dots rd pr k (s.readStatus).1).vblank = false ∧
    (dots rd pr k (s.readStatus).1).nmiLine = false
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State
/-- One part of `NesSpec.frame_end_interrupt_fires_as_on_chip`: A processor write to $2000 sets the interrupt output to on exactly when the written value enables the interrupt and the end-of-frame flag is set. -/
def _root_.NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_enable_exact : Prop :=
  ∀ (s : State) (d : UInt8),
    (s.cpuWrite 0x2000 d).1.nmiLine = ((d &&& 0x80 != 0) && s.vblank)
end Nes.Ppu.Proofs

/--PRIMARY SPEC
The picture chip's end-of-frame interrupt output follows the NTSC timing NESdev documents, both on the dot the console runs and on the chip's timing step alone: it turns on at line 241, dot 1, exactly when the game has enabled it, and a status-register read one dot before keeps the flag and the output off until line 261, dot 1. A write to $2000 sets the output to on exactly when the value enables the interrupt and the end-of-frame flag is set, so turning it off and on again during that period fires it again. A status read on that dot or just after it, and how the processor then takes the interrupt, are not covered here.
-/
def NesSpec.frame_end_interrupt_fires_as_on_chip : Prop :=
  NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_nmi_at_vblank
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_toggle
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_retrigger_cpuWrite
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_suppress
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_nmi_at_vblank_dot
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_suppress_dot
  ∧ NesSpec.Parts.frame_end_interrupt_fires_as_on_chip.T_PPU_5_enable_exact

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.Sprites Nes.Ppu.Proofs.SpriteEval
/-- One part of `NesSpec.sprite_search_picks_first_eight_on_line`: T-PPU-3 (sprite evaluation). Running evaluation dots 1–256 (`evalLine`) from dot 0 of a
line `L = s.scanline`, with any OAM: secondary OAM starts with the four OAM bytes of each sprite
of `(evalSpec oam L h).1` — the first ≤ 8 in-range sprites in OAM order — `evalSec`, the sprite
count latched at dot 257 (`evalSec >>> 2`) and `spr0Next` agree with it, and the sprite-overflow
flag (status bit 5) is set exactly when the declarative buggy-walk predicate
`(evalSpec oam L h).2` holds (never cleared). -/
def _root_.NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_3_eval : Prop :=
  ∀ (s : State) (hdot : s.dot = 0) (hsz : s.secOam.size = 32),
    let spec := evalSpec s.oam s.scanline.toNat (if s.sprTall then 16 else 8)
    let r := evalLine s
    spec.1.length ≤ 8 ∧
    (∀ k (hk : k < spec.1.length), ∀ b < 4,
      getByte r.secOam (4 * k + b) = getByte s.oam (4 * spec.1[k] + b)) ∧
    r.evalSec.toNat = 4 * spec.1.length ∧ (r.evalSec >>> 2).toNat = spec.1.length ∧
    r.spr0Next = decide (0 ∈ spec.1) ∧
    r.status = (if spec.2 then s.status ||| 0x20 else s.status) ∧
    r.sprOverflow = (s.sprOverflow || spec.2) ∧
    r.oam = s.oam ∧ r.scanline = s.scanline ∧ r.ctrl = s.ctrl

/-- One part of `NesSpec.sprite_search_picks_first_eight_on_line`: T-PPU-3 on the picture chip's
full per-dot step. From dot 0 of a visible line `L = s.scanline < 240` with rendering enabled
(and a 32-byte secondary OAM), after 256 real dots `Nes.Ppu.dot rd pr` (dots 1–256), whatever
the bus reads and the OAM address: secondary OAM starts with the four OAM bytes of each sprite
of `(evalSpec oam L h).1` (the search starts at sprite 0), `evalSec` and `evalSec >>> 2` agree
with its length, `spr0Next` says whether sprite 0 is in it, the sprite-overflow flag is
`old ∨ (evalSpec oam L h).2`; OAM, line, `ctrl` and mask are unchanged and the dot is 256. -/
def _root_.NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_3_ppuDot : Prop :=
  ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hr : s.rendering = true) (hl : s.scanline < 240) (hdot : s.dot = 0)
    (hsz : s.secOam.size = 32),
    let spec := evalSpec s.oam s.scanline.toNat (if s.sprTall then 16 else 8)
    spec.1.length ≤ 8 ∧
    (∀ k (hk : k < spec.1.length), ∀ b < 4,
      getByte (run (Nes.Ppu.dot rd pr) 256 s).secOam (4 * k + b) = getByte s.oam (4 * spec.1[k] + b)) ∧
    (run (Nes.Ppu.dot rd pr) 256 s).evalSec.toNat = 4 * spec.1.length ∧
    ((run (Nes.Ppu.dot rd pr) 256 s).evalSec >>> 2).toNat = spec.1.length ∧
    (run (Nes.Ppu.dot rd pr) 256 s).spr0Next = decide (0 ∈ spec.1) ∧
    (run (Nes.Ppu.dot rd pr) 256 s).sprOverflow = (s.sprOverflow || spec.2) ∧
    (run (Nes.Ppu.dot rd pr) 256 s).oam = s.oam ∧
    (run (Nes.Ppu.dot rd pr) 256 s).scanline = s.scanline ∧
    (run (Nes.Ppu.dot rd pr) 256 s).ctrl = s.ctrl ∧ (run (Nes.Ppu.dot rd pr) 256 s).dot = 256 ∧
    (run (Nes.Ppu.dot rd pr) 256 s).mask = s.mask
end Nes.Ppu.Proofs

namespace Nes.Ppu.Proofs
open Nes.Ppu Nes.Ppu.State Nes.Ppu.Render Nes.Ppu.Sprites Nes.Ppu.Bg
/-- One part of `NesSpec.sprite_search_picks_first_eight_on_line`: T-PPU-4 (clear). The dot landing on `(261, 1)` clears the sprite-0 flag. -/
def _root_.NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_4_clear : Prop :=
  ∀ (rd : UInt16 → UInt8) (palRd : UInt8 → UInt8) (s : State) (hd : (Ppu.dot rd palRd s).dot = 1) (hy : (Ppu.dot rd palRd s).scanline = 261),
    (Ppu.dot rd palRd s).spr0Hit = false
end Nes.Ppu.Proofs

/--PRIMARY SPEC
Running the picture chip's sprite-search step for dots 1 to 256, from the start of a line, selects the first sprites (in sprite-memory order, at most eight) that cover that line, copies their four bytes each to the line buffer, and sets (never clears) the sprite-overflow flag exactly when the faulty search NESdev documents would: once eight sprites are found, it checks the first byte of the next sprite, the second byte of the one after and so on, as if each were a vertical position, so it can miss a ninth sprite or report one that is not there. The picture chip's full per-dot step does the same during dots 1 to 256 on each visible line with rendering enabled, whatever it reads from video memory. The search always starts at sprite 0 (the real chip starts at the sprite-memory address, which is not modelled), and the picture chip's step clears the sprite-0 hit flag at dot 1 of the line before each frame (line 261).
-/
def NesSpec.sprite_search_picks_first_eight_on_line : Prop :=
  NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_3_eval
  ∧ NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_4_clear
  ∧ NesSpec.Parts.sprite_search_picks_first_eight_on_line.T_PPU_3_ppuDot
