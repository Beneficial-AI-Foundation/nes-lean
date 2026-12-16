import CODE.Nes.Cpu.Core

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cpu.Interrupts`. -/

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Run `sampleCycle` over a sequence of `(lines, poll)` with the I flag seen at the poll set. -/
def sampleMasked (st : IntState) : List (IntLines × Bool) → IntState
  | [] => st
  | (l, p) :: xs => sampleMasked (st.sampleCycle l true p) xs
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Memory after the three pushes of an interrupt entry. -/
def entryMem (s : State) (m : Mem) (pb : UInt8) : Mem :=
  ((m.write (0x100 ||| s.sp.toUInt16) (UInt16.hi s.pc)).write
    (0x100 ||| (s.sp - 1).toUInt16) (UInt16.lo s.pc)).write
    (0x100 ||| (s.sp - 2).toUInt16) pb
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Registers after an interrupt entry from `s` that loads `pc`: I set, `SP - 3`. -/
def entryCpu (s : State) (pc : UInt16) : State :=
  { s.setI true with sp := s.sp - 3, pc := pc }
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- The vector a BRK/IRQ/NMI sequence started with lines held at `lines` fetches: `$FFFA` for
NMI, or for BRK/IRQ when an NMI is pending by cycle 4 (latched before, or an edge in cycle 1). -/
def entryVector (k : IntKind) (st : IntState) (lines : IntLines) : UInt16 :=
  if k == .nmi || (k.hijackable && (st.nmiPending || (!st.nmiPrev && lines.nmi))) then
    IntKind.vecNmi else k.vector
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
set_option linter.unusedSimpArgs false
open Nes Nes.Cpu IntState MicroState
/-- Run `sampleCycle` over a sequence of `(lines, iFlag, poll)`. -/
def sampleAll (st : IntState) : List (IntLines × Bool × Bool) → IntState
  | [] => st
  | (l, i, p) :: xs => sampleAll (st.sampleCycle l i p) xs
end Nes.Cpu.Proofs
