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

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Sound

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: The sound sample channel's read address wraps from $FFFF to $8000. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_wrap : Prop :=
  ∀ (d : Dmc) (b : UInt8) (ha : d.curAddr = 0xFFFF) (hr : d.bytesRemaining ≠ 0) (hl : d.loop = false ∨ d.bytesRemaining ≠ 1),
    (dmaComplete d b).curAddr = 0x8000
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: When the sample channel is started (not looping, nothing playing), it reads exactly length x 16 + 1 bytes before stopping, where length is the value in its length register. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_length : Prop :=
  ∀ (d : Dmc) (b : UInt8) (hl : d.loop = false) (h0 : d.bytesRemaining = 0) (k : Nat),
    let s := setEnabled d true
    (k < d.lenReg.toNat * 16 + 1 → (fetchN b k s).bytesRemaining ≠ 0) ∧
    (fetchN b (d.lenReg.toNat * 16 + 1) s).bytesRemaining = 0
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: When a looping sample reads its last byte, it restarts from the start address with the full length, without raising an interrupt. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_loop : Prop :=
  ∀ (d : Dmc) (b : UInt8) (hl : d.loop = true) (h1 : d.bytesRemaining = 1),
    (dmaComplete d b).curAddr = d.startAddr ∧
    (dmaComplete d b).bytesRemaining = d.startLen ∧
    (dmaComplete d b).irqFlag = d.irqFlag
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: When a non-looping sample reads its last byte, the channel stops and raises its interrupt flag if interrupts are enabled for it. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_irq : Prop :=
  ∀ (d : Dmc) (b : UInt8) (hl : d.loop = false) (h1 : d.bytesRemaining = 1) (hi : d.irqFlag = false),
    (dmaComplete d b).irqFlag = d.irqEnable ∧ (dmaComplete d b).bytesRemaining = 0
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: A sample-channel memory fetch pauses the processor for 4 cycles in general, 3 cycles when it lands on a 'get' cycle or during a processor write (but 4 when both), and 2 cycles when it coincides with a sprite-memory copy. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_stall : Prop :=
  dmaStall true false false = 3 ∧ dmaStall false false false = 4 ∧
    dmaStall false true false = 3 ∧ dmaStall true true false = 4 ∧
    (∀ g w, dmaStall g w true = 2)
end Nes.Apu.Proofs

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: The pause function gives 3 cycles from a 'get' cycle and 4 from a 'put' cycle when no processor write or sprite-memory copy is flagged. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_stall_used : Prop :=
  Apu.Dmc.dmaStall true false false = 3 ∧ Apu.Dmc.dmaStall false false false = 4
end Nes.System.Proofs.DmcStall

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: With the reset line released, no sprite-memory copy and the fetch unit idle, a sample-fetch request on a processor read cycle leaves the processor unchanged for the 3 (from a 'get' cycle) or 4 (from a 'put' cycle) cycles of the pause, after which the fetch unit is idle and the sample buffer full. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.stall_console : Prop :=
  ∀ (n : Nes) (a : UInt16) (hr : n.resetLine = false) (hd : n.dma.active = false)
    (ha : n.dmcAlign = false) (h0 : n.dmcLeft = 0) (hreq : n.apu.dmc.dmaRequest = true)
    (hop : n.cpu.busOp = .read a),
    (∀ j, j ≤ (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat →
      (Nes.runCycles j n).cpu = n.cpu) ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).dmcLeft = 0 ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).dmcAlign = false ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).apu.dmc.bufferEmpty =
      false
end Nes.System.Proofs.DmcStall

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: With the reset line released, no sprite-memory copy and the fetch unit idle, a sample-fetch request on a processor write cycle starts no pause on that cycle. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.stall_waits_on_write : Prop :=
  ∀ (n : Nes) (a : UInt16) (v : UInt8) (hr : n.resetLine = false) (hd : n.dma.active = false)
    (ha : n.dmcAlign = false) (h0 : n.dmcLeft = 0) (hreq : n.apu.dmc.dmaRequest = true)
    (hop : n.cpu.busOp = .write a v),
    (Nes.stepCycle n).dmcLeft = 0
end Nes.System.Proofs.DmcStall

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: The sample channel asks for a byte exactly when its sample buffer is empty and bytes are left, and asks for its current address. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.request_rule : Prop :=
  ∀ d : Apu.Dmc, d.dmaRequest = (d.bufferEmpty && d.bytesRemaining != 0) ∧ d.dmaAddr = d.curAddr
end Nes.System.Proofs.DmcStall

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: The console's sample-fetch unit is busy exactly while a fetch is under way, a sprite-memory copy is realigning after one, or the sample buffer is empty with bytes left. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.dmc_halt_condition : Prop :=
  ∀ n : Nes, n.dmcBusy = true ↔
    (n.dmcLeft ≠ 0 ∨ n.dmcAlign = true ∨
      (n.apu.dmc.bufferEmpty = true ∧ n.apu.dmc.bytesRemaining ≠ 0))
end Nes.System.Proofs.DmcStall

namespace Nes.System.Proofs.DmcStall
open Nes.System Nes.System.Proofs
/-- One part of `NesSpec.sample_channel_reads_its_length_then_stops`: A started sample is read from $C000 + 64 x its address setting, each fetch moves to the next address (away from $FFFF and a looping sample's last byte), and the fetched byte fills the sample buffer. -/
def _root_.NesSpec.Parts.sample_channel_reads_its_length_then_stops.sample_bytes_in_order : Prop :=
  (∀ d : Apu.Dmc, d.bytesRemaining = 0 →
    (Apu.Dmc.setEnabled d true).curAddr = 0xC000 + d.addrReg.toUInt16 * 64) ∧
  (∀ (d : Apu.Dmc) (b : UInt8), d.bytesRemaining ≠ 0 → d.curAddr ≠ 0xFFFF →
    (d.loop = false ∨ d.bytesRemaining ≠ 1) →
    (Apu.Dmc.dmaComplete d b).curAddr = d.curAddr + 1) ∧
  (∀ (d : Apu.Dmc) (b : UInt8),
    (Apu.Dmc.dmaComplete d b).buffer = b ∧ (Apu.Dmc.dmaComplete d b).bufferEmpty = false)
end Nes.System.Proofs.DmcStall

/--PRIMARY SPEC
The sound chip's sample channel, started while idle with looping off, reads exactly 16 × its length setting + 1 bytes, starting at $C000 + 64 × its address setting and moving to the next address after each byte ($FFFF wraps to $8000), puts each byte in its sample buffer, and then stops, raising its interrupt if that is enabled; a looping sample restarts from its start address instead. The console's sample-fetch unit is busy exactly while the buffer is empty with bytes left, a fetch is under way or a sprite-memory copy is realigning after one; with the reset line released, no sprite-memory copy running and the unit idle, a request on a processor read cycle leaves the processor unchanged for 3 cycles from a 'get' cycle or 4 from a 'put' cycle, after which the sample buffer is full and the unit is idle again, and a request on a processor write cycle starts no pause on that cycle. The function giving the pause per byte returns those 3 and 4 cycles, and 3 during a processor write (4 if both) and 2 during a sprite-memory copy, as documented for the real chip; the cost of a fetch that overlaps a sprite-memory copy is not modelled.
-/
def NesSpec.sample_channel_reads_its_length_then_stops : Prop :=
  NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_wrap
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_length
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_loop
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_irq
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_stall
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.T_APU_3_stall_used
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.stall_console
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.stall_waits_on_write
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.request_rule
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.dmc_halt_condition
  ∧ NesSpec.Parts.sample_channel_reads_its_length_then_stops.sample_bytes_in_order
  ∧ NesSpec.runFrame_steps

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: In 4-step mode the sound frame sequencer clocks the envelopes at cycles 7457 and 22371, the envelopes and lengths at 14913 and 29829, nothing else, and is back at its start after 29830 cycles (apart from the interrupt flag). -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_four_step : Prop :=
  ∀ (s : FrameCounter) (h0 : s.cycle = 0) (hr : s.resetIn = 0) (hm : s.mode5 = false),
    (∀ k, 1 ≤ k → k ≤ 29830 → (tick (ticks (k - 1) s)).2 = ev4 k) ∧
    (∀ k, 0 < k → k < 29830 → (ticks k s).cycle ≠ 0) ∧
    ticks 29830 s = { s with irq := s.irq || !s.inhibit }
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: In 5-step mode the sound frame sequencer clocks the envelopes at cycles 7457 and 22371, the envelopes and lengths at 14913 and 37281 (nothing at 29829), and is back exactly at its start after 37282 cycles. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_five_step : Prop :=
  ∀ (s : FrameCounter) (h0 : s.cycle = 0) (hr : s.resetIn = 0) (hm : s.mode5 = true),
    (∀ k, 1 ≤ k → k ≤ 37282 → (tick (ticks (k - 1) s)).2 = ev5 k) ∧
    (tick (ticks 29828 s)).2 = 0 ∧
    (∀ k, 0 < k → k < 37282 → (ticks k s).cycle ≠ 0) ∧
    ticks 37282 s = s
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: The sound frame sequencer's interrupt flag is set from cycle 29828 of the 4-step sequence on, unless inhibited; it never changes in 5-step mode; and it is cleared by writing $4017 with bit 6 set or by reading $4015. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_irq : Prop :=
  (∀ s : FrameCounter, s.cycle = 0 → s.resetIn = 0 → s.mode5 = false →
      ∀ k, k ≤ 29830 → (ticks k s).irq = (s.irq || (!s.inhibit && decide (29828 ≤ k)))) ∧
    (∀ s : FrameCounter, s.cycle = 0 → s.resetIn = 0 → s.mode5 = true →
      ∀ k, k ≤ 37282 → (ticks k s).irq = s.irq) ∧
    (∀ s : FrameCounter, (tick s).1.irq = true →
      s.irq = true ∨ (s.mode5 = false ∧ s.inhibit = false)) ∧
    (∀ (fc : FrameCounter) (v : UInt8) (odd : Bool), v &&& 0x40 ≠ 0 →
      (write4017 fc v odd).irq = false) ∧
    (∀ fc : FrameCounter, (clearIrq fc).irq = false ∧ (clearIrq fc).irqLine = false)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: After a write to $4017 the frame sequencer restarts in the written mode after 3 or 4 cycles; that cycle clocks envelopes and lengths exactly when 5-step mode was selected. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_immediate : Prop :=
  ∀ (fc : FrameCounter) (v : UInt8) (odd : Bool),
    let w := write4017 fc v odd
    let d := if odd then 3 else 2
    (tick (ticks d w)).2 = (if v &&& 0x80 != 0 then 3 else 0) ∧
    (ticks (d + 1) w).cycle = 0 ∧ (ticks (d + 1) w).resetIn = 0 ∧
    (ticks (d + 1) w).mode5 = (v &&& 0x80 != 0)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: A write to $4017 stores bit 7 as the 5-step mode and bit 6 as the interrupt inhibit, and clears the interrupt flag exactly when bit 6 is set. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.write_bits : Prop :=
  ∀ (fc : FrameCounter) (v : UInt8) (odd : Bool),
    (write4017 fc v odd).mode5 = (v &&& 0x80 != 0) ∧
    (write4017 fc v odd).inhibit = (v &&& 0x40 != 0) ∧
    (write4017 fc v odd).irq = (fc.irq && !(v &&& 0x40 != 0))
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: With no length write waiting, one sound chip cycle ticks the frame sequencer once, clocks the envelopes of both pulse channels and the noise channel on a quarter-frame event, and clocks the length counters of those three and the triangle on a half-frame event. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.units_clocked : Prop :=
  ∀ a : Apu, a.haltMask = 0 → a.loadMask = 0 →
    a.tick.fc = a.fc.tick.1 ∧
    a.tick.p1.env =
      (if a.fc.tick.2 &&& evQuarter != 0 then a.p1.env.quarterFrame else a.p1.env) ∧
    a.tick.p2.env =
      (if a.fc.tick.2 &&& evQuarter != 0 then a.p2.env.quarterFrame else a.p2.env) ∧
    a.tick.noise.env =
      (if a.fc.tick.2 &&& evQuarter != 0 then a.noise.env.quarterFrame else a.noise.env) ∧
    a.tick.p1.len = (if a.fc.tick.2 &&& evHalf != 0 then a.p1.len.halfFrame else a.p1.len) ∧
    a.tick.p2.len = (if a.fc.tick.2 &&& evHalf != 0 then a.p2.len.halfFrame else a.p2.len) ∧
    a.tick.tri.len = (if a.fc.tick.2 &&& evHalf != 0 then a.tri.len.halfFrame else a.tri.len) ∧
    a.tick.noise.len =
      (if a.fc.tick.2 &&& evHalf != 0 then a.noise.len.halfFrame else a.noise.len)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.System
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: A read of $4015 on the console bus leaves the frame interrupt flag clear, and a console write to $4017 is the frame sequencer's $4017 write with the inverted parity of the console clock. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.console_registers : Prop :=
  (∀ n : Nes, (n.cpuRead 0x4015).1.apu.fc.irq = false) ∧
    (∀ (n : Nes) (v : UInt8),
      (n.cpuWrite 0x4017 v).apu.fc = n.apu.fc.write4017 v (!n.clkOdd))
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.System
/-- One part of `NesSpec.frame_sequencer_clocks_on_documented_cycles`: In a console clock step whose processor cycle reads $4015, with no sprite-memory copy and no sample fetch in progress, the frame interrupt flag is clear at the end of the step, also when that step's own frame sequencer tick sets it. -/
def _root_.NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.read_clears_in_step : Prop :=
  ∀ n : Nes, n.dma.active = false → n.dmcBusy = false → n.cpu.busOp = .read 0x4015 →
    (Nes.stepCycle n).apu.fc.irq = false
end Nes.Apu.Proofs

/--PRIMARY SPEC
The sound frame sequencer runs its 4-step and 5-step sequences on the documented cycles and repeats exactly; with no length write waiting, each quarter-frame event clocks the envelopes of both pulse channels and the noise channel and each half-frame event the length counters of those three and the triangle (the triangle's linear counter and the sweeps are not covered). Writing $4017 takes bit 7 as the 5-step mode and bit 6 as the interrupt inhibit, which clears the interrupt flag and keeps it from being set, and the sequence restarts in the written mode 3 or 4 cycles later (the console passes the inverted parity of the write cycle). The flag is set in the last three cycles of a 4-step sequence unless inhibited and never in 5-step mode, and a read of $4015 on the console bus clears it, also in a processor read cycle whose own sequencer tick sets it, where NESdev documents that the real chip keeps the flag (not modelled).
-/
def NesSpec.frame_sequencer_clocks_on_documented_cycles : Prop :=
  NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_four_step
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_five_step
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_irq
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.T_APU_1_immediate
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.write_bits
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.units_clocked
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.console_registers
  ∧ NesSpec.Parts.frame_sequencer_clocks_on_documented_cycles.read_clears_in_step

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: The 32 note-length values the sound chip loads equal the documented length table. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.lengthTable_values : Prop :=
  (List.range 32).map (fun i => lengthLoad i.toUInt8) = lengthTableDoc
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A halted length counter does not count down. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_halt : Prop :=
  ∀ (l : Length) (h : l.halt = true),
    l.halfFrame = l
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A volume envelope counts down from 15 to 0 in 15 steps, one step at a time; at 0 it restarts at 15 when looping and stays at 0 otherwise. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.envelope_decay : Prop :=
  (∀ l : Bool, Nat.repeat (Envelope.nextDecay · l) 15 15 = 0) ∧
    Envelope.nextDecay 0 true = 15 ∧ Envelope.nextDecay 0 false = 0 ∧
    (∀ d : Fin 16, d.val ≠ 0 → ∀ l, Envelope.nextDecay d.val.toUInt8 l = d.val.toUInt8 - 1)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A tone channel's sweep unit silences the channel exactly when its period is below 8 or its target period is above $7FF. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_mute : Prop :=
  ∀ (s : Sweep) (ones : Bool) (p : UInt16),
    s.muted ones p = true ↔ p < 8 ∨ s.target ones p > 0x7FF
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: When sweeping down, the first tone channel subtracts the shifted period and one more (ones' complement), as on the real chip. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.pulse1_negate_ones_complement : Prop :=
  ∀ (s : Sweep) (p : UInt16) (hn : s.negate = true) (hc : (p >>> s.shift.toUInt16).toNat < p.toNat),
    s.target true p = p - (p >>> s.shift.toUInt16) - 1
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: When sweeping down, the second tone channel subtracts exactly the shifted period (two's complement), as on the real chip. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.pulse2_negate_twos_complement : Prop :=
  ∀ (s : Sweep) (p : UInt16) (hn : s.negate = true) (hc : (p >>> s.shift.toUInt16).toNat < p.toNat),
    s.target false p = p - (p >>> s.shift.toUInt16)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: The noise channel's random-number generator in long mode repeats only after 32767 steps. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.noise_lfsr_period : Prop :=
  lfsrFirstReturn 40000 0 1 = 32767
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A length counter loaded while its channel is enabled takes the table value at bits 7–3 of the written byte. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_load : Prop :=
  ∀ (l : Length) (v : UInt8), (l.load true v).counter = lengthLoad (v >>> 3)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A length counter that is not halted and not 0 counts down by one on a half-frame clock. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_dec : Prop :=
  ∀ (l : Length), l.halt = false → l.counter ≠ 0 → l.halfFrame.counter = l.counter - 1
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A volume envelope clocked with its start flag set goes to level 15; clocked without it and with its divider at 0, it takes one decay step. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.envelope_clock : Prop :=
  (∀ e : Envelope, e.start = true → e.quarterFrame.decay = 15) ∧
    (∀ e : Envelope, e.start = false → e.divider = 0 →
      e.quarterFrame.decay = Envelope.nextDecay e.decay e.loop)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: A tone channel whose sweep unit mutes it (in the channel's own negate mode) outputs 0. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_silences : Prop :=
  ∀ p : Pulse, p.sweep.muted p.ones p.period = true → p.output = 0
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: The first tone channel powers on in the ones'-complement sweep mode and the second in the two's-complement mode, and a sound-chip clock, register write or reset changes neither. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.channel_negate_mode : Prop :=
  Apu.powerOn.p1.ones = true ∧ Apu.powerOn.p2.ones = false ∧
    (∀ a : Apu, a.tick.p1.ones = a.p1.ones ∧ a.tick.p2.ones = a.p2.ones) ∧
    (∀ (a : Apu) (addr : UInt16) (v : UInt8) (odd : Bool),
      (a.write addr v odd).p1.ones = a.p1.ones ∧ (a.write addr v odd).p2.ones = a.p2.ones) ∧
    (∀ a : Apu, a.reset.p1.ones = a.p1.ones ∧ a.reset.p2.ones = a.p2.ones)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: When its timer is 0, a noise-channel tick steps the random-number generator in the channel's own mode. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.noise_uses_mode : Prop :=
  ∀ n : Noise, n.timer = 0 → n.tick.lfsr = lfsrStep n.mode n.lfsr
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.tone_and_noise_units_behave_as_documented`: When sweeping up, a tone channel's target period is the period plus the shifted period. -/
def _root_.NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_up : Prop :=
  ∀ (s : Sweep) (ones : Bool) (p : UInt16), s.negate = false →
    s.target ones p = p + (p >>> s.shift.toUInt16)
end Nes.Apu.Proofs

/--PRIMARY SPEC
A length counter loaded while its channel is enabled takes the value at bits 7–3 of the written byte in the documented 32-entry table, and on a half-frame clock a halted counter does not change while any other nonzero counter counts down by one; a volume envelope clocked with its start flag set goes to level 15, and clocked with its divider at 0 it lowers a level from 1 to 15 by one (so from 15 it reaches 0 in 15 steps), then restarts at 15 when looping or stays at 0. A tone channel outputs 0 whenever its sweep unit mutes it, which is exactly when its period is below 8 or its target period is above $7FF; sweeping up, the target is the period plus the shifted period, and sweeping down (with a nonzero shift and period) the second tone channel subtracts the shifted period and the first one more, as documented for the real chip; each channel has its mode from power-on and keeps it through every sound-chip clock, register write and reset. On a tick with its timer at 0 the noise generator takes one step in the mode its mode bit selects; in long mode, started from 1, the sequence first returns to 1 after exactly 32767 steps, and the short mode's period is not covered.
-/
def NesSpec.tone_and_noise_units_behave_as_documented : Prop :=
  NesSpec.Parts.tone_and_noise_units_behave_as_documented.lengthTable_values
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_halt
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.envelope_decay
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_mute
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.pulse1_negate_ones_complement
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.pulse2_negate_twos_complement
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.noise_lfsr_period
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_load
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.length_dec
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.envelope_clock
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_silences
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.channel_negate_mode
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.noise_uses_mode
  ∧ NesSpec.Parts.tone_and_noise_units_behave_as_documented.sweep_up

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The exact mixing formula never decreases when the first tone channel's level increases. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_p1 : Prop :=
  ∀ {p1 p1' : Nat} (p2 t n d : Nat) (h : p1 ≤ p1'),
    mix p1 p2 t n d ≤ mix p1' p2 t n d
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The exact mixing formula never decreases when the second tone channel's level increases. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_p2 : Prop :=
  ∀ {p2 p2' : Nat} (p1 t n d : Nat) (h : p2 ≤ p2'),
    mix p1 p2 t n d ≤ mix p1 p2' t n d
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The exact mixing formula never decreases when the triangle channel's level increases. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_t : Prop :=
  ∀ {t t' : Nat} (p1 p2 n d : Nat) (h : t ≤ t'),
    mix p1 p2 t n d ≤ mix p1 p2 t' n d
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The exact mixing formula never decreases when the noise channel's level increases. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_n : Prop :=
  ∀ {n n' : Nat} (p1 p2 t d : Nat) (h : n ≤ n'),
    mix p1 p2 t n d ≤ mix p1 p2 t n' d
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The exact mixing formula never decreases when the sample channel's level increases. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_d : Prop :=
  ∀ {d d' : Nat} (p1 p2 t n : Nat) (h : d ≤ d'),
    mix p1 p2 t n d ≤ mix p1 p2 t n d'
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: Each entry of the emulator's table for the two tone channels is the documented mixing formula, scaled to 16 bits and rounded. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_pulseTable : Prop :=
  ∀ i < 31, pulseLevels.getD i 0 = roundFrac (65535 * (9588 * i)) (812800 + 10000 * i)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: Each entry of the emulator's table for the triangle, noise and sample channels is the documented mixing formula, scaled to 16 bits and rounded. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_tndTable : Prop :=
  ∀ k < 203, tndLevels.getD k 0 = roundFrac (65535 * (16367 * k)) (2432900 + 10000 * k)
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The emulator's tone-channel mixing table is within half a 16-bit step of the exact mixing formula. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_pulseTable_err : Prop :=
  ∀ i < 31,
    pulseOut i ≤ frac (pulseLevels.getD i 0) 65535 + frac 1 131070 ∧
      frac (pulseLevels.getD i 0) 65535 ≤ pulseOut i + frac 1 131070
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The emulator's triangle/noise/sample mixing table is within 0.013 of the exact mixing formula, for all channel levels. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_tndTable_err : Prop :=
  ∀ {t n d : Nat} (ht : t < 16) (hn : n < 16) (hd : d < 128),
    tndOut t n d ≤ frac (tndLevels.getD (3 * t + 2 * n + d) 0) 65535 + frac 13 1000 ∧
    frac (tndLevels.getD (3 * t + 2 * n + d) 0) 65535 ≤ tndOut t n d + frac 13 1000
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/--PRIMARY SPEC
The two lookup tables the running emulator reads when it mixes hold exactly the documented lists of 16-bit mixing levels, in order: 31 levels for the two tone channels and 203 for the triangle, noise and sample channels.
-/
def _root_.NesSpec.emulator_mixing_tables_hold_documented_levels : Prop :=
  pulseTable.toList.map UInt16.toNat = pulseLevels ∧ tndTable.toList.map UInt16.toNat = tndLevels

/--PRIMARY SPEC
The emulator's mixing function never overflows: for any five channel levels, its 16-bit output is the tone-channel mixing level picked by the sum of the two tone levels plus the other channels' mixing level picked by 3 × triangle + 2 × noise + sample, capped at 65535. Each channel level is first taken modulo 16 (modulo 128 for the sample channel), and the mixing levels are those of the documented lists.
-/
def _root_.NesSpec.mixing_function_never_overflows : Prop := ∀ p1 p2 t n d : UInt8,
  (Nes.Apu.mixSample p1 p2 t n d).toNat = min 65535
    (Nes.Apu.pulseLevels.getD ((p1 &&& 15).toNat + (p2 &&& 15).toNat) 0 +
      Nes.Apu.tndLevels.getD (3 * (t &&& 15).toNat + 2 * (n &&& 15).toNat + (d &&& 127).toNat) 0)

/--PRIMARY SPEC
The sound chip's output sample is the emulator's mixing function applied to the current outputs of its five channels: the two tone channels, the triangle, the noise and the sample channel, in that order.
-/
def _root_.NesSpec.output_sample_mixes_all_five_channels : Prop := ∀ a : Nes.Apu.Apu,
  a.sample = Nes.Apu.mixSample a.p1.output a.p2.output a.tri.output a.noise.output a.dmc.output
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: The emulator's 16-bit mixer output never decreases when one channel's level goes up within its hardware range (0 to 15, 0 to 127 for the sample channel). -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.sample_monotone : Prop :=
  (∀ p1 p1' p2 t n d : UInt8, p1 ≤ p1' → p1' < 16 →
    mixSample p1 p2 t n d ≤ mixSample p1' p2 t n d) ∧
  (∀ p1 p2 p2' t n d : UInt8, p2 ≤ p2' → p2' < 16 →
    mixSample p1 p2 t n d ≤ mixSample p1 p2' t n d) ∧
  (∀ p1 p2 t t' n d : UInt8, t ≤ t' → t' < 16 →
    mixSample p1 p2 t n d ≤ mixSample p1 p2 t' n d) ∧
  (∀ p1 p2 t n n' d : UInt8, n ≤ n' → n' < 16 →
    mixSample p1 p2 t n d ≤ mixSample p1 p2 t n' d) ∧
  (∀ p1 p2 t n d d' : UInt8, d ≤ d' → d' < 128 →
    mixSample p1 p2 t n d ≤ mixSample p1 p2 t n d')
end Nes.Apu.Proofs

namespace Nes.Apu.Proofs
open Nes.Apu
/-- One part of `NesSpec.mixing_levels_follow_documented_formula`: For channel levels in their hardware ranges, the emulator's 16-bit mixer output, read as a fraction of 65535, is within 0.013 plus half a 16-bit step of the exact mixing formula. -/
def _root_.NesSpec.Parts.mixing_levels_follow_documented_formula.sample_error : Prop :=
  ∀ p1 p2 t n d : UInt8, p1 < 16 → p2 < 16 → t < 16 → n < 16 → d < 128 →
    mix p1.toNat p2.toNat t.toNat n.toNat d.toNat ≤
      frac (mixSample p1 p2 t n d).toNat 65535 + frac 1 131070 + frac 13 1000 ∧
    frac (mixSample p1 p2 t n d).toNat 65535 ≤
      mix p1.toNat p2.toNat t.toNat n.toNat d.toNat + frac 1 131070 + frac 13 1000
end Nes.Apu.Proofs

/--PRIMARY SPEC
The exact documented mixing formula never gets quieter when any channel's level goes up, and the two documented lists of 16-bit mixing levels are that formula scaled to 16 bits and rounded: the 31 tone-channel levels are within half a 16-bit step of it, and the 203 levels for the triangle, noise and sample channels within 0.013 for every combination of their levels. The sound chip's output sample is the emulator's mixing function applied to its five channels' current outputs; that function reads tables holding exactly those lists, adds the tone level picked by the sum of the two tone levels to the other level picked by 3 × triangle + 2 × noise + sample (each level taken modulo 16, the sample's modulo 128), and caps the sum at 65535, so it never overflows. With every level in its hardware range (0 to 15, 0 to 127 for the sample channel), turning one channel up never makes the output sample quieter, and the output sample, read as a fraction of 65535, is within 0.013 plus half a 16-bit step of the exact formula.
-/
def NesSpec.mixing_levels_follow_documented_formula : Prop :=
  NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_p1
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_p2
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_t
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_n
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_mono_d
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_pulseTable
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_tndTable
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_pulseTable_err
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.T_APU_2_tndTable_err
  ∧ NesSpec.emulator_mixing_tables_hold_documented_levels
  ∧ NesSpec.mixing_function_never_overflows
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.sample_monotone
  ∧ NesSpec.output_sample_mixes_all_five_channels
  ∧ NesSpec.Parts.mixing_levels_follow_documented_formula.sample_error
