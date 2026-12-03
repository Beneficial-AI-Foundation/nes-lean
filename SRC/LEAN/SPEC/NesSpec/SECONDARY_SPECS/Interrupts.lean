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
# Processor: interrupts (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (B bit). An interrupt entry leaves bit 4 (B) of the register P unchanged and
sets I; the pushed copy has B = 1 for BRK (`P|$30`) and B = the register's bit 4 for NMI/IRQ
(`P|$20`), i.e. B = 0 whenever the register's B is clear.
-/
def _root_.NesSpec.T_CPU_7_B_only_pushed : Prop :=
  ∀ (s : State) (pc : UInt16),
    (entryCpu s pc).p &&& 0x10 = s.p &&& 0x10 ∧ (entryCpu s pc).i = true ∧
    (s.p ||| 0x30) &&& 0x10 = 0x10 ∧ (s.p ||| 0x20) &&& 0x10 = s.p &&& 0x10
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (entry, BRK). Executing opcode `$00` from a boundary: 7 cycles, pushes
`PC + 2` and `P|$30` (B = 1), `SP - 3`, I = 1, `PC = mem16[entryVector .brk …]` (`$FFFE`, or
`$FFFA` when hijacked).
-/
def _root_.NesSpec.T_CPU_7_brk : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hop : m.read c.ms.cpu.pc = 0),
    let s := c.ms.cpu
    let m' := entryMem { s with pc := s.pc + 2 } m (s.p ||| 0x30)
    let v := entryVector .brk c.ints lines
    let r := Core.runCycles 7 c lines m
    (∀ j, 1 ≤ j → j < 7 → (Core.runCycles j c lines m).1.ms.pos ≠ 0) ∧
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read v) (m'.read (v + 1)))
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (entry, NMI/IRQ). From a boundary at which `Core.boundary` requested an NMI or
IRQ sequence, with lines held at `lines`: no boundary in cycles 1–6; after cycle 7 the stack
holds `PCH, PCL, P|$20` (B as in the register, bit 5 set), `SP - 3`, I = 1 and
`PC = mem16[entryVector k …]`.
-/
def _root_.NesSpec.T_CPU_7_entry : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (k : IntKind) (hk : k = .nmi ∨ k = .irq) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = true) (hsw : c.ms.suppressWrites = false) (hkind : c.kind = k),
    let s := c.ms.cpu
    let m' := entryMem s m (s.p ||| 0x20)
    let v := entryVector k c.ints lines
    let r := Core.runCycles 7 c lines m
    (∀ j, 1 ≤ j → j < 7 → (Core.runCycles j c lines m).1.ms.pos ≠ 0) ∧
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read v) (m'.read (v + 1)))
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (hijack, core layer). A BRK with an NMI pending (latched before it, or an NMI
edge in its first cycle) still takes 7 cycles and pushes `PC + 2` and `P|$30` (B = 1), but ends
at `PC = mem16[$FFFA]`.
-/
def _root_.NesSpec.T_CPU_7_hijack : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hop : m.read c.ms.cpu.pc = 0) (hn : c.ints.nmiPending = true ∨ (c.ints.nmiPrev = false ∧ lines.nmi = true)),
    let s := c.ms.cpu
    let m' := entryMem { s with pc := s.pc + 2 } m (s.p ||| 0x30)
    let r := Core.runCycles 7 c lines m
    (∀ j, 1 ≤ j → j < 7 → (Core.runCycles j c lines m).1.ms.pos ≠ 0) ∧
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read 0xFFFA) (m'.read 0xFFFB))
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (hijack mid-BRK, core layer). A BRK fetched at a boundary with the NMI line
inactive before it and asserted from cycle `j ∈ {2,3,4}` on (the edge is sampled in cycle `j`):
cycles 1–6 stay inside the sequence; after 7 cycles the stack holds `PC + 2` and `P|$30`
(B = 1, bit 5 set), `SP - 3`, I = 1, `PC = mem16[$FFFA]`, the NMI is consumed
(`nmiPending = false`), and — since the line stays asserted (no new edge) — no NMI sequence is
requested at any later cycle (`kind ≠ .nmi` after `7 + n` cycles, for every `n`).
-/
def _root_.NesSpec.T_CPU_7_hijack_mid : Prop :=
  ∀ (c : Core) (irq : Nat → Bool) (m : Mem) (j : Nat) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hop : m.read c.ms.cpu.pc = 0) (hpend : c.ints.nmiPending = false) (hprev : c.ints.nmiPrev = false) (hpoll : c.ints.pollNmi = false) (hj : 2 ≤ j ∧ j ≤ 4),
    let s := c.ms.cpu
    let m' := entryMem { s with pc := s.pc + 2 } m (s.p ||| 0x30)
    let ls := hjNmiFrom j irq
    let r := runSched 7 ls c m
    (∀ k, 1 ≤ k → k < 7 → (runSched k ls c m).1.ms.pos ≠ 0) ∧
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read 0xFFFA) (m'.read 0xFFFB)) ∧
      r.1.ints.nmiPending = false ∧
      ∀ n, hjQuiet (runSched (7 + n) ls c m).1
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (IRQ masked, core layer, one cycle). If the IRQ poll latch is clear, I is set
at the start of the instruction (`iBefore`, or the current I at an opcode fetch) and stays set
after this cycle's micro-op, and no IRQ sequence is running, then after the cycle (any lines,
any byte read) the latch is still clear, I is still set and no IRQ sequence has been started.
-/
def _root_.NesSpec.T_CPU_7_irq_masked_core : Prop :=
  ∀ (c : Core) (lines : IntLines) (v : UInt8) (hp : c.ints.pollIrq = false) (hI0 : c.ms.cpu.i = true) (hIb : c.iBefore = true) (hI1 : (c.ms.complete v).cpu.i = true) (hk : c.kind ≠ .irq),
    let c' := c.complete lines v
    c'.ints.pollIrq = false ∧ c'.ms.cpu.i = true ∧ c'.iBefore = true ∧ c'.kind ≠ .irq
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (NMI latency, end to end over `Core`). From an instruction boundary of the
core (next opcode fetched, not halted, not a JAM opcode), with an NMI edge already latched or
arriving in the first cycle, no RESET pending or asserted, and the lines held constant: within
`n ≤ maxCycles + 7 = 15` cycles the core is at a boundary with I set and
`PC = mem16[$FFFA]` (read from the memory as it stands, after the entry's pushes). Ordinary
instructions: the NMI is taken after the instruction (`T_CPU_7_nmi_taken`) and entered in 7
cycles (`T_CPU_7_entry`); BRK is hijacked (`T_CPU_7_hijack`, 7 cycles).
-/
def _root_.NesSpec.T_CPU_7_nmi_latency : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hjam : classify (decode (m.read c.ms.cpu.pc)) ≠ .jam) (hrst : c.ints.resetPending = false) (hr : lines.reset = false) (hn : c.ints.nmiPending = true ∨ (c.ints.nmiPrev = false ∧ lines.nmi = true)),
    ∃ n, 7 ≤ n ∧ n ≤ maxCycles + 7 ∧
    (Core.runCycles n c lines m).1.ms.pos = 0 ∧
    (Core.runCycles n c lines m).1.ms.cpu.i = true ∧
    (Core.runCycles n c lines m).1.ms.cpu.pc =
      UInt16.ofLoHi ((Core.runCycles n c lines m).2.read 0xFFFA)
        ((Core.runCycles n c lines m).2.read 0xFFFB)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (NMI latency, edge mid-instruction). From an instruction boundary that fetches
an opcode (no sequence requested, not halted, no RESET, detectors idle for NMI: line low, no
edge latched, no NMI/IRQ poll latched), with lines `hjNmiFrom j (fun _ => irq)`: the NMI line low before the
instruction's 1-based cycle `j` and asserted (held) from cycle `j` on, IRQ constant, no RESET.
If the edge falls inside the instruction (cycles `1 … j-1` do not end it) and no JAM opcode is
fetched in the window, then `d` cycles after the edge, with
`d ≤ (maxCycles - (j - 1)) + maxCycles + 7` (rest of the instruction + 15; ≤ 22 for `j ≥ 2`),
the core is at a boundary with I set and `PC = mem16[$FFFA]`. Ordinary instructions: the
current instruction ends (`T_CPU_7_nmi_latency_mid`); if its poll already happened, the next
instruction polls the NMI (or an IRQ sequence requested at the boundary is hijacked). BRK: an
edge in cycles 2–4 hijacks it (`T_CPU_7_hijack_mid`, 7 cycles); in cycles 5–7 the handler's
first instruction runs and then the NMI is taken.
-/
def _root_.NesSpec.T_CPU_7_nmi_latency_edge : Prop :=
  ∀ (c : Core) (irq : Bool) (m : Mem) (j : Nat) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hrst : c.ints.resetPending = false) (hprev : c.ints.nmiPrev = false) (hpend : c.ints.nmiPending = false) (hpoll : c.ints.pollNmi = false) (hpirq : c.ints.pollIrq = false) (hj : 1 ≤ j) (hin : ∀ k, 1 ≤ k → k < j → (runSched k (hjNmiFrom j fun _ => irq) c m).1.ms.pos ≠ 0) (hjam : ∀ n, n ≤ 2 * maxCycles + 7 →
      (runSched n (hjNmiFrom j fun _ => irq) c m).1.ms.pos = 0 →
      (runSched n (hjNmiFrom j fun _ => irq) c m).1.ms.intPending = false →
      classify (decode ((runSched n (hjNmiFrom j fun _ => irq) c m).2.read
        (runSched n (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.pc)) ≠ .jam),
    ∃ d, d ≤ (maxCycles - (j - 1)) + maxCycles + 7 ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.pos = 0 ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.i = true ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.pc =
      UInt16.ofLoHi ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).2.read 0xFFFA)
        ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).2.read 0xFFFB)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (NMI latency, edge mid-instruction, invariant form). From a core in the middle
of an ordinary (non-JAM) instruction (`LatMid`: `cyc` cycles done, `1 ≤ cyc`), no RESET, lines
held constant, with an NMI edge latched or sampled in the next cycle: within
`n ≤ (8 - cyc) + 15` cycles (the rest of the instruction, then at most `maxCycles + 7`) the core
is at a boundary with I set and `PC = mem16[$FFFA]`, provided the opcode fetched at the
instruction's end (if any) is not JAM.
-/
def _root_.NesSpec.T_CPU_7_nmi_latency_mid : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (h : LatMid c) (hr : lines.reset = false) (hn : c.ints.nmiPending = true ∨ (c.ints.nmiPrev = false ∧ lines.nmi = true)) (hjam : ∀ n, n ≤ 8 → (Core.runCycles n c lines m).1.ms.pos = 0 →
      (Core.runCycles n c lines m).1.ms.intPending = false →
      classify (decode ((Core.runCycles n c lines m).2.read
        (Core.runCycles n c lines m).1.ms.cpu.pc)) ≠ .jam),
    ∃ n, n ≤ (maxCycles - c.cyc.toNat) + maxCycles + 7 ∧
    (Core.runCycles n c lines m).1.ms.pos = 0 ∧
    (Core.runCycles n c lines m).1.ms.cpu.i = true ∧
    (Core.runCycles n c lines m).1.ms.cpu.pc =
      UInt16.ofLoHi ((Core.runCycles n c lines m).2.read 0xFFFA)
        ((Core.runCycles n c lines m).2.read 0xFFFB)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
T-CPU-7 (NMI taken after the current instruction). From an instruction boundary of the
core where the next opcode is fetched (no sequence requested, not halted), executing an
ordinary instruction (not BRK = `$00`, not JAM), with an NMI edge already latched or arriving in
the opcode-fetch cycle, no RESET, and lines held constant: the instruction polls (every
instruction has a poll cycle before its last cycle; branches poll in cycle 1), so after its
`k ∈ [2, 8]` cycles the core is at the next boundary with the NMI sequence requested
(`kind = nmi`, vector `$FFFA`, pushes not suppressed).
-/
def _root_.NesSpec.T_CPU_7_nmi_taken : Prop :=
  ∀ (c : Core) (lines : IntLines) (m : Mem) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hbrk : m.read c.ms.cpu.pc ≠ 0) (hjam : classify (decode (m.read c.ms.cpu.pc)) ≠ .jam) (hrst : c.ints.resetPending = false) (hr : lines.reset = false) (hn : c.ints.nmiPending = true ∨ (c.ints.nmiPrev = false ∧ lines.nmi = true)),
    ∃ k, 2 ≤ k ∧ k ≤ maxCycles ∧
    (Core.runCycles k c lines m).1.ms.pos = 0 ∧
    (Core.runCycles k c lines m).1.ms.intPending = true ∧
    (Core.runCycles k c lines m).1.ms.suppressWrites = false ∧
    (Core.runCycles k c lines m).1.kind = .nmi
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
While the NMI line stays asserted (no new edge), a quiet core stays quiet: no NMI sequence
is ever requested, for any number of cycles and any instructions.
-/
def _root_.NesSpec.hj_quiet_run : Prop :=
  ∀ (n : Nat) (ls : Nat → IntLines) (c : Core) (m : Mem) (hl : ∀ k, (ls k).nmi = true) (h : hjQuiet c),
    hjQuiet (runSched n ls c m).1
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
Running the processor for a + b cycles is running it for a cycles and then b more cycles, with the rest of the interrupt-line schedule.
-/
def _root_.NesSpec.runSched_add : Prop :=
  ∀ (a b : Nat) (ls : Nat → IntLines) (c : Core) (m : Mem),
    runSched (a + b) ls c m =
    runSched b (fun k => ls (a + k)) (runSched a ls c m).1 (runSched a ls c m).2
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/--SECONDARY SPEC
Running the processor with interrupt lines that never change is the same as running it with those fixed lines.
-/
def _root_.NesSpec.runSched_const : Prop :=
  ∀ (n : Nat) (l : IntLines) (c : Core) (m : Mem),
    runSched n (fun _ => l) c m = Core.runCycles n c l m
end Nes.Cpu.Proofs
