import SPEC.NesSpec.Model.System.Clock
import SPEC.NesSpec.Model.System.Dma
import SPEC.NesSpec.Model.Cpu.InterruptsLatency

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.System.Interrupts`. -/

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- The machine of one cycle just before `Core.complete` (after the RESET latch, the `preDots`
dots, the CPU's bus access with the open-bus latch, the remaining dot), and the byte read or
written. Valid when no DMA runs (`stepCycle` then takes the CPU branch). -/
def busAccess (n : Nes) : Nes × UInt8 :=
  match n.cpu.busOp with
  | .read a =>
    let (n, v) := n.cpuRead a
    (Nes.ppuDots (3 - preDots) { n with bus := n.bus.latch v }, v)
  | .write a v =>
    let n := n.cpuWrite a v
    (Nes.ppuDots (3 - preDots) { n with bus := n.bus.latch v }, v)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- The machine of one cycle just before `Core.complete` (after the RESET latch, the `preDots`
dots, the CPU's bus access with the open-bus latch, the remaining dot), and the byte read or
written. Valid when no DMA runs (`stepCycle` then takes the CPU branch). -/
def cpuPre (n : Nes) : Nes × UInt8 := busAccess (Nes.ppuDots preDots n.latchReset).apuTick
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- The interrupt lines the CPU core samples in the cycle starting from `n`. -/
def cycleLines (n : Nes) : IntLines := (cpuPre n).1.lines
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- The bus byte the CPU core completes the cycle starting from `n` with. -/
def cycleData (n : Nes) : UInt8 := (cpuPre n).2
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- The core driven by a line schedule `ls` and a bus-data stream `vs` (cycle `i` completes
with `ls i`, `vs i`). -/
def coreRun (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) : Nat → Core
  | 0 => c
  | k + 1 => (coreRun ls vs c k).complete (ls k) (vs k)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- Lines sampled by the CPU in system cycle `i` of the run from `n`. -/
def sysLines (n : Nes) (i : Nat) : IntLines := cycleLines (Nes.runCycles i n)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Cpu Nes.Cpu.Proofs MicroState
/-- Bus byte of the CPU in system cycle `i` of the run from `n`. -/
def sysData (n : Nes) (i : Nat) : UInt8 := cycleData (Nes.runCycles i n)
end Nes.System.Proofs
