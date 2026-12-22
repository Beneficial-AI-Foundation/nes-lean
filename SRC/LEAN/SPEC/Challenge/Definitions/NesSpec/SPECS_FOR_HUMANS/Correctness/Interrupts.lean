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
import SPEC.NesSpec.SECONDARY_SPECS.Interrupts

-- Hypotheses are named as in the original theorems, even where the statement does not use the name.
set_option linter.unusedVariables false

/-!
# Interrupts

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.masked_interrupt_requests_never_taken`: T-CPU-7 (IRQ masked, decision layer). Starting from a state whose IRQ poll latch is
clear (any state just after `ack`, or after a poll that saw I = 1), any sequence of cycles whose
polls see I = 1 never selects IRQ at a boundary, whatever the lines do. -/
def _root_.NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked : Prop :=
  ∀ (st : IntState) (xs : List (IntLines × Bool)) (h : st.pollIrq = false),
    (sampleMasked st xs).atBoundary ≠ .irq
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.masked_interrupt_requests_never_taken`: T-CPU-7 (IRQ masked, core layer). Run `n` cycles from a core whose IRQ poll latch is
clear, with I set at the start and after every cycle (no CLI/PLP/RTI clearing it), and no IRQ
sequence running: the IRQ poll latch stays clear and no IRQ sequence is ever started, whatever
the (constant) lines and memory. -/
def _root_.NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_run : Prop :=
  ∀ (n : Nat) (c : Core) (lines : IntLines) (m : Mem) (hp : c.ints.pollIrq = false) (hIb : c.iBefore = true) (hk : c.kind ≠ .irq) (hI : ∀ j ≤ n, (Core.runCycles j c lines m).1.ms.cpu.i = true),
    (Core.runCycles n c lines m).1.ints.pollIrq = false ∧
    (Core.runCycles n c lines m).1.kind ≠ .irq
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.masked_interrupt_requests_never_taken`: T-CPU-7 (IRQ masked, derived from the opcode). From a boundary that fetches an opcode
(no interrupt sequence pending, not halted) with I = 1 and the IRQ poll latch clear, if the
opcode is not CLI (`$58`), PLP (`$28`) or RTI (`$40`), then for *any* line schedule (IRQ, NMI
and RESET arbitrary) every cycle of the instruction — up to and including the cycle that reaches
the next boundary — keeps I = 1 and the IRQ poll latch clear, and no IRQ sequence is requested
(`kind ≠ .irq`). SEI keeps I = 1; BRK sets it; nothing else touches it. -/
def _root_.NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_opcode : Prop :=
  ∀ (c : Core) (ls : Nat → IntLines) (m : Mem) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hI : c.ms.cpu.i = true) (hp : c.ints.pollIrq = false) (hop : m.read c.ms.cpu.pc ≠ 0x58 ∧ m.read c.ms.cpu.pc ≠ 0x28 ∧ m.read c.ms.cpu.pc ≠ 0x40) (n : Nat) (hn : 1 ≤ n) (hin : ∀ k, 1 ≤ k → k < n → (runSched k ls c m).1.ms.pos ≠ 0),
    (runSched n ls c m).1.ints.pollIrq = false ∧ (runSched n ls c m).1.kind ≠ .irq ∧
    (runSched n ls c m).1.ms.cpu.i = true
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs
/-- One part of `NesSpec.masked_interrupt_requests_never_taken`: T-CPU-7 (IRQ masked, any line schedule). Run k cycles of the core under any interrupt-line schedule and any bus-data stream, from a core with the IRQ poll latch clear, I set at the start and after every cycle, and no IRQ sequence running: the latch stays clear and no IRQ sequence is started. -/
def _root_.NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_any : Prop :=
  ∀ (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) (k : Nat) (hp : c.ints.pollIrq = false) (hIb : c.iBefore = true) (hk : c.kind ≠ .irq) (hI : ∀ j ≤ k, (coreRun ls vs c j).ms.cpu.i = true),
    (coreRun ls vs c k).ints.pollIrq = false ∧ (coreRun ls vs c k).kind ≠ .irq
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs
/-- One part of `NesSpec.masked_interrupt_requests_never_taken`: T-CPU-7 (IRQ masked, whole console). With the reset line off and no sprite-memory copy or sample fetch in the first k console cycles, a processor with the IRQ poll latch clear, I set at the start and after every cycle, and no IRQ sequence running still has the latch clear and no IRQ sequence after the k cycles. -/
def _root_.NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_console : Prop :=
  ∀ (n : Nes.System.Nes) (k : Nat) (hrst : n.resetLine = false) (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false) (hp : n.cpu.ints.pollIrq = false) (hIb : n.cpu.iBefore = true) (hk : n.cpu.kind ≠ .irq) (hI : ∀ j ≤ k, (Nes.runCycles j n).cpu.ms.cpu.i = true),
    (Nes.runCycles k n).cpu.ints.pollIrq = false ∧ (Nes.runCycles k n).cpu.kind ≠ .irq
end Nes.Cpu.Proofs

/--PRIMARY SPEC
While the interrupt-disable flag is set and no instruction clears it (CLI, PLP or RTI), an ordinary interrupt request is never taken, with no request already latched and no ordinary interrupt sequence under way at the start, whatever the interrupt lines do. This holds for the processor on its own and for the processor inside the whole console while the reset line is off and no sprite-memory copy or sample fetch is in progress; the console runs each frame as such clock steps. A request already latched at the start is not covered.
-/
def NesSpec.masked_interrupt_requests_never_taken : Prop :=
  NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked
  ∧ NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_run
  ∧ NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_opcode
  ∧ NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_any
  ∧ NesSpec.Parts.masked_interrupt_requests_never_taken.T_CPU_7_irq_masked_console
  ∧ NesSpec.runFrame_steps

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.pending_nmi_takes_over_interrupt_vector`: T-CPU-7 (hijack, decision layer). A BRK or IRQ sequence whose vector is chosen while an
NMI is pending fetches the NMI vector `$FFFA` and consumes the NMI. -/
def _root_.NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_decision : Prop :=
  ∀ (st : IntState) (k : IntKind) (hk : k = .brk ∨ k = .irq) (h : st.nmiPending = true),
    st.vectorFetch k = (IntKind.vecNmi, { st with nmiPending := false })
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.pending_nmi_takes_over_interrupt_vector`: T-CPU-7 (NMI too late to hijack). The same BRK with the NMI edge in cycle `j ≥ 5`
(after the vector was chosen in cycle 5): it fetches `$FFFE`, and for `j ≤ 7` the NMI is still
pending after the 7 cycles (it is taken after the handler's first instruction). -/
def _root_.NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_late : Prop :=
  ∀ (c : Core) (irq : Nat → Bool) (m : Mem) (j : Nat) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = false) (hh : c.ms.cpu.halted = false) (hop : m.read c.ms.cpu.pc = 0) (hpend : c.ints.nmiPending = false) (hprev : c.ints.nmiPrev = false) (hpoll : c.ints.pollNmi = false) (hj : 5 ≤ j),
    let s := c.ms.cpu
    let m' := entryMem { s with pc := s.pc + 2 } m (s.p ||| 0x30)
    let r := runSched 7 (hjNmiFrom j irq) c m
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read 0xFFFE) (m'.read 0xFFFF)) ∧
      r.1.ints.nmiPending = decide (j ≤ 7) ∧ r.1.kind ≠ .nmi
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.pending_nmi_takes_over_interrupt_vector`: An IRQ sequence with no NMI pending and no NMI edge in its first cycle loads `$FFFE`. -/
def _root_.NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_entry_irq : Prop :=
  ∀ (st : IntState) (lines : IntLines) (h : st.nmiPending = false) (hl : st.nmiPrev = true ∨ lines.nmi = false),
    entryVector .irq st lines = IntKind.vecIrq
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.pending_nmi_takes_over_interrupt_vector`: T-CPU-7 (hijack, IRQ sequence). An IRQ sequence with the NMI line going active in its cycle `j ≥ 1` and staying active ends after 7 cycles at the address stored at `$FFFA` for `j ≤ 4` and at `$FFFE` for `j ≥ 5`, with the NMI still pending exactly when `5 ≤ j ≤ 7`. -/
def _root_.NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_irq : Prop :=
  ∀ (c : Core) (irq : Nat → Bool) (m : Mem) (j : Nat) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = true) (hsw : c.ms.suppressWrites = false) (hkind : c.kind = .irq) (hpend : c.ints.nmiPending = false) (hprev : c.ints.nmiPrev = false) (hpoll : c.ints.pollNmi = false) (hpirq : c.ints.pollIrq = false) (hrst : c.ints.resetPending = false) (hj : 1 ≤ j),
    let s := c.ms.cpu
    let m' := entryMem s m (s.p ||| 0x20)
    let v : UInt16 := if j ≤ 4 then 0xFFFA else 0xFFFE
    let r := runSched 7 (hjNmiFrom j irq) c m
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read v) (m'.read (v + 1))) ∧
      r.1.ints.nmiPending = decide (5 ≤ j ∧ j ≤ 7) ∧
      r.1.ms.intPending = false ∧ r.1.ints.resetPending = false
end Nes.Cpu.Proofs

/--PRIMARY SPEC
In the processor's interrupt logic, a BRK or ordinary interrupt sequence that chooses its handler address while a non-maskable interrupt (NMI) is pending takes the NMI address at $FFFA and consumes the NMI (NESdev's page 'CPU interrupts' calls this hijacking); with no NMI pending or arriving, an ordinary interrupt chooses $FFFE. In the processor core on flat memory, a BRK instruction or an ordinary interrupt sequence takes 7 cycles and pushes the return address and status, and an NMI whose line goes active in cycles 1 to 4 of it and stays active (for BRK, also one already pending) takes over: the handler starts at the address stored at $FFFA. If the NMI arrives in cycles 5 to 7, too late for the address chosen in cycle 5, the original handler starts at the address stored at $FFFE and the NMI stays pending. The interrupt lines are looked at once per cycle, so the effects of an NMI signal lasting only part of a cycle are not modelled.
-/
def NesSpec.pending_nmi_takes_over_interrupt_vector : Prop :=
  NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_decision
  ∧ NesSpec.T_CPU_7_hijack
  ∧ NesSpec.T_CPU_7_hijack_mid
  ∧ NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_late
  ∧ NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_hijack_irq
  ∧ NesSpec.T_CPU_7_brk
  ∧ NesSpec.T_CPU_7_entry
  ∧ NesSpec.Parts.pending_nmi_takes_over_interrupt_vector.T_CPU_7_entry_irq

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.nmi_stays_pending_until_served`: T-CPU-7 (NMI latency, decision layer). An NMI edge sampled in some cycle sets
`nmiPending`; it survives any further cycles (only `vectorFetch` clears it), so the next poll
cycle latches `pollNmi`, and the following boundary selects `.nmi` (or `.reset`). -/
def _root_.NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_latch : Prop :=
  ∀ (st : IntState) (l : IntLines) (i p : Bool) (xs : List (IntLines × Bool × Bool)) (l' : IntLines) (i' : Bool) (h : st.nmiPrev = false) (hl : l.nmi = true),
    let st' := (sampleAll (st.sampleCycle l i p) xs).sampleCycle l' i' true
    st'.pollNmi = true ∧ (st'.atBoundary = .nmi ∨ st'.atBoundary = .reset)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement
/-- One part of `NesSpec.nmi_stays_pending_until_served`: T-CPU-7 (NMI latency, edge inside an IRQ sequence). From a boundary at which an IRQ
sequence was requested (pushes on, no RESET, not halted, NMI line low with no edge latched,
poll latches clear as after `ack`), with the NMI line asserted (held) from the sequence's
1-based cycle `j ∈ [1, 7]` on and IRQ constant: an edge in cycles 1–4 hijacks the sequence
(`PC = mem16[$FFFA]` after its 7 cycles); in cycles 5–7 the sequence loads `$FFFE`, the
handler's first instruction runs and then the NMI is taken. Either way, `d` cycles after the
edge, `d ≤ (7 - (j - 1)) + maxCycles + 7`, the core is at a boundary with I set and
`PC = mem16[$FFFA]` (provided no JAM opcode is fetched at the end of the sequence). -/
def _root_.NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_latency_edge_irq : Prop :=
  ∀ (c : Core) (irq : Bool) (m : Mem) (j : Nat) (hpos : c.ms.pos = 0) (hint : c.ms.intPending = true) (hsw : c.ms.suppressWrites = false) (hkind : c.kind = .irq) (hh : c.ms.cpu.halted = false) (hrst : c.ints.resetPending = false) (hprev : c.ints.nmiPrev = false) (hpend : c.ints.nmiPending = false) (hpoll : c.ints.pollNmi = false) (hpirq : c.ints.pollIrq = false) (hj : 1 ≤ j) (hj7 : j ≤ 7) (hjam : (runSched 7 (hjNmiFrom j fun _ => irq) c m).1.ms.intPending = false →
      classify (decode ((runSched 7 (hjNmiFrom j fun _ => irq) c m).2.read
        (runSched 7 (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.pc)) ≠ .jam),
    ∃ d, d ≤ (7 - (j - 1)) + maxCycles + 7 ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.pos = 0 ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.i = true ∧
    (runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).1.ms.cpu.pc =
      UInt16.ofLoHi ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).2.read 0xFFFA)
        ((runSched (j - 1 + d) (hjNmiFrom j fun _ => irq) c m).2.read 0xFFFB)
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs
/-- One part of `NesSpec.nmi_stays_pending_until_served`: T-CPU-7 (NMI held, one cycle). One cycle of the clocked core, with any interrupt lines and any bus byte: if the cycle sees an NMI edge (line low before, high now), or an NMI is already pending and the cycle is not cycle 5 of an interrupt sequence (where the handler address is fetched), the NMI is pending after the cycle. -/
def _root_.NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_held : Prop :=
  ∀ (c : Core) (l : IntLines) (v : UInt8) (h : (c.ints.nmiPrev = false ∧ l.nmi = true) ∨
      (c.ints.nmiPending = true ∧ ¬ (c.ms.pos ≠ 0 ∧ c.kind.isSeq = true ∧ c.cyc + 1 = 5))),
    (c.complete l v).ints.nmiPending = true
end Nes.Cpu.Proofs

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu Nes.System Nes.System.Proofs
/-- One part of `NesSpec.nmi_stays_pending_until_served`: T-CPU-7 (NMI held, whole console). With the reset line off and no sprite-memory copy or sample fetch in the first k console cycles, a processor with an NMI pending still has it pending after the k cycles, provided none of them is cycle 5 of an interrupt sequence (where the handler address is fetched). -/
def _root_.NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_held_console : Prop :=
  ∀ (n : Nes.System.Nes) (k : Nat) (hrst : n.resetLine = false) (hdma : ∀ i, i < k → (Nes.runCycles i n).dma.active = false) (hdmc : ∀ i, i < k → (Nes.runCycles i n).dmcBusy = false) (hp : n.cpu.ints.nmiPending = true) (hv : ∀ j < k, ¬ ((Nes.runCycles j n).cpu.ms.pos ≠ 0 ∧
      (Nes.runCycles j n).cpu.kind.isSeq = true ∧ (Nes.runCycles j n).cpu.cyc + 1 = 5)),
    (Nes.runCycles k n).cpu.ints.nmiPending = true
end Nes.Cpu.Proofs

/--PRIMARY SPEC
In the processor's interrupt logic, once the edge of a non-maskable interrupt (NMI) is seen, any number of further cycles without an interrupt entry leave it pending, so the next polling cycle selects the NMI (or a reset) for the following instruction boundary. In the processor core, whatever the interrupt lines and bus data, an NMI edge seen in a cycle leaves the NMI pending after that cycle, and a pending NMI stays pending through any cycle other than the one in which an interrupt sequence fetches its handler address; inside the whole console, while the reset line is off and no sprite-memory copy or sample fetch is in progress, a pending NMI likewise stays pending through any run of such cycles, and the console runs each frame as a sequence of these clock steps. In the processor core on flat memory, an NMI that arrives during an ordinary instruction (started with no interrupt pending, polled or requested) or during an ordinary interrupt sequence and stays asserted, with the ordinary interrupt line held steady and the reset line off, starts the NMI handler (at the address stored at $FFFA, with interrupts masked) within 23 cycles of its arrival (22 if it arrives after the instruction's first cycle or during the sequence), provided no instruction fetched in that time stops the processor; an NMI arriving at another time, such as during an NMI or reset sequence, is not covered by this bound.
-/
def NesSpec.nmi_stays_pending_until_served : Prop :=
  NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_latch
  ∧ NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_held
  ∧ NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_held_console
  ∧ NesSpec.T_CPU_7_nmi_latency_edge
  ∧ NesSpec.Parts.nmi_stays_pending_until_served.T_CPU_7_nmi_latency_edge_irq
  ∧ NesSpec.runFrame_steps
