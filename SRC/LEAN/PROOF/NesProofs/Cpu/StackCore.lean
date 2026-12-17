import CODE.Nes.Cpu.Core
import PROOF.NesProofs.Cpu.Stack
import PROOF.NesProofs.Cpu.Refinement.CoreRuns

/-!
# `Nes.Cpu.Proofs.StackCore` — `PHA; PLA` on the clocked core

## Spec

* `T_CPU_6_pha_pla_core`: from any clocked core (`Core`, what the console runs) at an
  instruction boundary of a running processor with no interrupt sequence requested, no RESET
  and no NMI edge latched, with `$48` (PHA) at `pc` and `$68` (PLA) at `pc + 1` (the latter not
  the pushed stack cell), on flat memory with the interrupt lines idle: 7 cycles of
  `Core.runCycles` end at a boundary with no interrupt requested, the processor at
  `{ s with pc := pc + 2 }.setZN s.a`, and memory `m` with `A` written at `stackAddr s.sp`.

## Proof

* `core_c1`, `core_c2`: the first two cycles (opcode fetch, PHA's dummy read). The second is
  PHA's polling cycle, so the poll latches inherited from the start core are overwritten with
  the idle detector outputs: after it the detectors are `IntState.init`.
* From there `CoreRuns.runCycles_good` (wave 10) says the core runs the micro-machine
  (`tail_ms`, `tail_mem`); `mc_*` compute the five remaining micro-machine cycles.
-/

set_option linter.unusedSimpArgs false

namespace Nes.Cpu.Proofs.StackCore
open Nes Nes.Cpu

theorem uops_48 : uops 0x48 = #[.dummyReadPc, .pushExec] := by decide +kernel
theorem decode_48' : decode 0x48 = ⟨.PHA, .imp, 3, false, true⟩ := by decide +kernel
theorem decode_68' : decode 0x68 = ⟨.PLA, .imp, 4, false, true⟩ := by decide +kernel
theorem uops_68 : uops 0x68 = #[.dummyReadPc, .peekStackInc, .pullExec] := by decide +kernel

/-! ## The micro-machine, cycle by cycle -/

theorem mc_fetch (ms : MicroState) (m : Mem) (hp : ms.pos = 0) (hi : ms.intPending = false)
    (hh : ms.cpu.halted = false) :
    ms.cycle m = ({ ms with
        op := m.read ms.cpu.pc
        pos := 1
        inInt := false
        suppressWrites := false
        vec := 0xFFFE
        crossed := false
        cpu := { ms.cpu with pc := ms.cpu.pc + 1 } }, m) := by
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, hp, hi, hh]

theorem mc_pha1 (ms : MicroState) (m : Mem) (hp : ms.pos = 1) (ho : ms.op = 0x48) :
    ms.cycle m = ({ ms with pos := 2 }, m) := by
  obtain ⟨cpu, op, pos, addr, base, data, crossed, intPending, inInt, sw, vec⟩ := ms
  simp only at hp ho
  subst hp ho
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, MicroState.curOp,
    MicroState.exec, MicroState.advance, MicroState.skips, uops_48, uops_68, decode_48',
    decode_68', MicroState.stackAddr, stackAddr]

theorem mc_pha2 (ms : MicroState) (m : Mem) (hp : ms.pos = 2) (ho : ms.op = 0x48) :
    ms.cycle m = ({ ms with pos := 0, cpu := { ms.cpu with sp := ms.cpu.sp - 1 } },
      m.write (stackAddr ms.cpu.sp) ms.cpu.a) := by
  obtain ⟨cpu, op, pos, addr, base, data, crossed, intPending, inInt, sw, vec⟩ := ms
  simp only at hp ho
  subst hp ho
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, MicroState.curOp,
    MicroState.exec, MicroState.advance, MicroState.skips, uops_48, uops_68, decode_48',
    decode_68', MicroState.stackAddr, stackAddr]

theorem mc_pla1 (ms : MicroState) (m : Mem) (hp : ms.pos = 1) (ho : ms.op = 0x68) :
    ms.cycle m = ({ ms with pos := 2 }, m) := by
  obtain ⟨cpu, op, pos, addr, base, data, crossed, intPending, inInt, sw, vec⟩ := ms
  simp only at hp ho
  subst hp ho
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, MicroState.curOp,
    MicroState.exec, MicroState.advance, MicroState.skips, uops_48, uops_68, decode_48',
    decode_68', MicroState.stackAddr, stackAddr]

theorem mc_pla2 (ms : MicroState) (m : Mem) (hp : ms.pos = 2) (ho : ms.op = 0x68) :
    ms.cycle m = ({ ms with pos := 3, cpu := { ms.cpu with sp := ms.cpu.sp + 1 } }, m) := by
  obtain ⟨cpu, op, pos, addr, base, data, crossed, intPending, inInt, sw, vec⟩ := ms
  simp only at hp ho
  subst hp ho
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, MicroState.curOp,
    MicroState.exec, MicroState.advance, MicroState.skips, uops_48, uops_68, decode_48',
    decode_68', MicroState.stackAddr, stackAddr]

theorem mc_pla3 (ms : MicroState) (m : Mem) (hp : ms.pos = 3) (ho : ms.op = 0x68) :
    ms.cycle m = ({ ms with pos := 0, cpu := ms.cpu.ldA (m.read (stackAddr ms.cpu.sp)) }, m) := by
  obtain ⟨cpu, op, pos, addr, base, data, crossed, intPending, inInt, sw, vec⟩ := ms
  simp only at hp ho
  subst hp ho
  simp [MicroState.cycle, MicroState.busOp, MicroState.complete, MicroState.curOp,
    MicroState.exec, MicroState.advance, MicroState.skips, uops_48, uops_68, decode_48',
    decode_68', MicroState.stackAddr, stackAddr]

/-! ## The clocked core: the first two cycles of PHA -/

theorem core_c1 (c : Core) (m : Mem) (hp : c.ms.pos = 0) (hi : c.ms.intPending = false)
    (hh : c.ms.cpu.halted = false) (h1 : m.read c.ms.cpu.pc = 0x48)
    (hr : c.ints.resetPending = false) (hn : c.ints.nmiPending = false) :
    Core.cycle c Core.idle m =
      ({ ms := (c.ms.cycle m).1
         ints := { nmiPrev := false, nmiPending := false, irqPending := false,
                   resetPending := false, pollNmi := c.ints.pollNmi, pollIrq := c.ints.pollIrq }
         cyc := 1
         kind := .none
         iBefore := c.ms.cpu.i }, m) := by
  obtain ⟨⟨⟨a, x, y, sp, pc, p, halted⟩, op, pos, addr, base, data, crossed, intPending, inInt,
    sw, vec⟩, ⟨nmiPrev, nmiPending, irqPending, resetPending, pollNmi, pollIrq⟩, cyc, kind,
    iBefore⟩ := c
  simp only at hp hi hh h1 hr hn
  subst hp hi hh hr hn
  simp [Core.cycle, Core.busOp, MicroState.busOp, Core.complete, MicroState.complete,
    MicroState.cycle, h1, Core.pollAt, decode_48', isPollCycle, IntState.sampleCycle, Core.idle,
    IntKind.isSeq, Instr.isBranch]

theorem core_c2 (c : Core) (m : Mem) (hp : c.ms.pos = 1) (ho : c.ms.op = 0x48)
    (hi : c.ms.intPending = false) (hk : c.kind = .none) (hc : c.cyc = 1)
    (hr : c.ints.resetPending = false) (hn : c.ints.nmiPending = false) :
    Core.cycle c Core.idle m =
      ({ ms := (c.ms.cycle m).1
         ints := IntState.init
         cyc := 2
         kind := .none
         iBefore := c.iBefore }, m) := by
  obtain ⟨⟨⟨a, x, y, sp, pc, p, halted⟩, op, pos, addr, base, data, crossed, intPending, inInt,
    sw, vec⟩, ⟨nmiPrev, nmiPending, irqPending, resetPending, pollNmi, pollIrq⟩, cyc, kind,
    iBefore⟩ := c
  simp only at hp ho hi hk hc hr hn
  subst hp ho hi hk hc hr hn
  simp [Core.cycle, Core.busOp, MicroState.busOp, Core.complete, MicroState.complete,
    MicroState.cycle, MicroState.curOp, MicroState.exec, MicroState.advance, MicroState.skips,
    uops_48, Core.pollAt, decode_48', isPollCycle, IntState.sampleCycle, Core.idle,
    IntKind.isSeq, Instr.isBranch, IntState.init]

/-! ## The remaining five cycles: detectors idle, so the core runs the micro-machine -/

open Refinement.CoreRuns in
theorem tail_ms (C : Core) (m : Mem) (h1 : C.ints = IntState.init)
    (h2 : C.ms.intPending = false) (h3 : C.ms.vec = 0xFFFE) (h4 : C.kind = .none) :
    (Core.runCycles 5 C Core.idle m).1.ms = (iter 5 C.ms m).1 := by
  rw [← runCycles_good 5 C m ⟨h1, h2, h3, Or.inl h4⟩]

open Refinement.CoreRuns in
theorem tail_mem (C : Core) (m : Mem) (h1 : C.ints = IntState.init)
    (h2 : C.ms.intPending = false) (h3 : C.ms.vec = 0xFFFE) (h4 : C.kind = .none) :
    (Core.runCycles 5 C Core.idle m).2 = (iter 5 C.ms m).2 := by
  rw [← runCycles_good 5 C m ⟨h1, h2, h3, Or.inl h4⟩]

end Nes.Cpu.Proofs.StackCore

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu StackCore Refinement.CoreRuns

/-! ## Seven cycles of `PHA; PLA` on the clocked core -/

/-- `PHA; PLA` on the clocked core the console runs, from any boundary with no interrupt
requested, no RESET and no NMI edge latched, on flat memory with the interrupt lines idle. -/
theorem T_CPU_6_pha_pla_core (c : Core) (m : Mem) (hp : c.ms.pos = 0) (hi : c.ms.intPending = false)
    (hh : c.ms.cpu.halted = false) (h1 : m.read c.ms.cpu.pc = 0x48)
    (h2 : m.read (c.ms.cpu.pc + 1) = 0x68) (hc : c.ms.cpu.pc + 1 ≠ stackAddr c.ms.cpu.sp)
    (hr : c.ints.resetPending = false) (hn : c.ints.nmiPending = false) :
    (Core.runCycles 7 c Core.idle m).1.ms.pos = 0 ∧
    (Core.runCycles 7 c Core.idle m).1.ms.intPending = false ∧
    (Core.runCycles 7 c Core.idle m).1.ms.cpu =
      ({ c.ms.cpu with pc := c.ms.cpu.pc + 2 }).setZN c.ms.cpu.a ∧
    (Core.runCycles 7 c Core.idle m).2 = m.write (stackAddr c.ms.cpu.sp) c.ms.cpu.a := by
  have e1 := core_c1 c m hp hi hh h1 hr hn
  have f1 := mc_fetch c.ms m hp hi hh
  rw [f1] at e1
  rw [Core.runCycles, e1]
  dsimp only
  rw [Core.runCycles, core_c2 _ m rfl (by exact h1) (by exact hi) rfl rfl rfl rfl]
  dsimp only
  rw [tail_ms _ m rfl (by rw [mc_pha1 _ m rfl h1]; exact hi) (by rw [mc_pha1 _ m rfl h1]) rfl,
    tail_mem _ m rfl (by rw [mc_pha1 _ m rfl h1]; exact hi) (by rw [mc_pha1 _ m rfl h1]) rfl]
  rw [mc_pha1 _ m rfl h1]
  have ho : (m.write (stackAddr c.ms.cpu.sp) c.ms.cpu.a).read (c.ms.cpu.pc + 1) = 0x68 := by
    simp only [stack_read_write, Ne.symm hc, ↓reduceIte, h2]
  simp only [iter, mc_pha1, mc_pha2, mc_fetch, mc_pla1, mc_pla2, mc_pla3, h1, hi, hh, ho]
  have hpc : c.ms.cpu.pc + 1 + 1 = c.ms.cpu.pc + 2 := by rw [UInt16.add_assoc]; rfl
  simp only [_root_.UInt8.sub_add_cancel, stack_read_write, ↓reduceIte, hpc, State.ldA,
    and_true, true_and]

end Nes.Cpu.Proofs
