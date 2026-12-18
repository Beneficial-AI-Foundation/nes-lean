# Statements proposed by the spec review

Source: "Spec review: nes-lean, the 35 specs named in specs.csv", commit `359e024`, reviewed
10 December 2026; its sections "Replacement text" and "Proposed new specs", copied here so
that every task in `PROGRESS.md` can cite the statement it has to state and prove.
`REVIEW_PLAN.md` says how each block is used.

How to read this file:

- **The proofs are not in this repository.** Where a status line says "proved (shard-NN)" or
  names a `scratch/` file, the reviewer proved it in their own working folder. Treat that as
  evidence that the statement is provable with the three standard axioms, and prove it again
  here. Where it says "in-repo" or "the repo's", the named theorem exists under
  `SRC/LEAN/PROOF`.
- Three statements were left unproved by the reviewer: `core_runs_microStep`, `sample_error`
  and `valid_files_load`. Two depend on theorems proved only with `bv_decide`:
  `sprite_search_picks_first_eight_on_line` (`T_PPU_3_ppuDot`) and
  `example_programs_are_correct` (`hb_measure`).
- Spec names changed in task R.8 (decision D12): each block title gives the current name and
  "(was `<old>`)". The blocks themselves keep the reviewer's names, as copied.
- The `NesReview.*` namespaces are the reviewer's. In this repository a new conjunct of a
  PRIMARY spec is `NesSpec.Parts.<primary>.<part>`, and a statement shared by several
  primaries is a SECONDARY spec (see `CLAUDE.md`).
- Each replacement shows the reviewer's full list of conjuncts. This project keeps every
  existing part and adds the new ones, except where `PROGRESS.md` → Decisions says a part
  is removed (`REVIEW_PLAN.md` section 3, rule R2).
- Indentation inside the Lean blocks was lost in the export (continuation lines start with
  one space). Re-indent when copying; `match` arms and `let` bodies need it.
- "M07a", "B1", "DM2" and similar are the reviewer's names for mutants: wrong
  implementations that satisfied the old statement. A replacement "kills" a mutant when the
  mutant no longer satisfies it.

## Replacement text
**Shared bridges** (conjoined by the replacements below)
```lean
namespace NesReview
open Nes.System
/-- Shared bridge: `runFrame`/`runFrameAudio` (what `nes run` and `nes_core_frame` run per
frame) are `k ≤ fuel` console clock steps, then `clearFrameReady`. -/
def runFrame_steps : Prop :=
 (∀ (n : Nes) (fuel : Nat), ∃ k, k ≤ fuel ∧
 (∀ j, 0 < j → j < k → (Nes.runCycles j n).frame = n.frame) ∧
 ((0 < k ∧ (Nes.runCycles k n).frame ≠ n.frame ∧
 n.runFrame fuel = (Nes.runCycles k n).clearFrameReady) ∨
 (k = fuel ∧ (∀ j, 0 < j → j ≤ k → (Nes.runCycles j n).frame = n.frame) ∧
 n.runFrame fuel = Nes.runCycles k n))) ∧
 (∀ (n : Nes) (ds : Nes.Frontend.Downsampler) (fuel : Nat),
 (n.runFrameAudio ds fuel).1 = n.runFrame fuel)
/-- Shared bridge: the console bus sends cartridge-space reads to the cartridge (S03, S23). -/
def cart_bus : Prop :=
 (∀ (n : Nes) (a : UInt16), 0x4018 ≤ a → n.cpuRead a = (n, n.cart.cpuRead a n.bus.last)) ∧
 (∀ (cart : Nes.Cart.Cart) (ciram : ByteArray) (h : ciram.size = 2048) (a : UInt16),
 (a &&& 0x3FFF) < 0x2000 → Nes.ppuPeek cart ciram h a = cart.ppuRead (a &&& 0x3FFF))
/-- Shared bridge: the mixer the emulator runs saturates, and `Apu.sample` feeds it (S04, S33). -/
def sample_formula : Prop := ∀ p1 p2 t n d : UInt8,
 (Nes.Apu.mixSample p1 p2 t n d).toNat = min 65535
 (Nes.Apu.pulseLevels.getD ((p1 &&& 15).toNat + (p2 &&& 15).toNat) 0 +
 Nes.Apu.tndLevels.getD (3 * (t &&& 15).toNat + 2 * (n &&& 15).toNat + (d &&& 127).toNat) 0)
def sample_wiring : Prop := ∀ a : Nes.Apu.Apu,
 a.sample = Nes.Apu.mixSample a.p1.output a.p2.output a.tri.output a.noise.output a.dmc.output
end NesReview
```
Status: all blocks in this section type-check (`scratch/merge/ReportBlocks.lean`). `runFrame_steps` is proved with the standard axioms (`scratch/merge/M01_frame_bridge.lean`), `cart_bus` by shard-01, `sample_formula` by `decide +kernel` (shard-01, shard-06), and `sample_wiring` by `rfl`.

**`cycle_model_matches_instruction_model`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S05
open Nes Nes.Cpu
/-- From an idle boundary, on flat memory with idle lines, the clocked core the console runs
ends, after `microStep`'s cycle count, at a boundary with `microStep`'s registers and memory. -/
def core_runs_microStep : Prop :=
 ∀ (s : State) (m : Mem), s.halted = false →
 let r := Core.runCycles (microStep s m).2.2 (Core.ofState s) Core.idle m
 r.1.ms.pos = 0 ∧ r.1.ms.cpu = (microStep s m).1 ∧ r.2 = (microStep s m).2.1
def cycle_model_matches_instruction_model : Prop :=
 NesSpec.cycle_model_matches_instruction_model ∧ core_runs_microStep ∧
 NesSpec.Parts.interrupt_wiring.T_SYS_4_cpu_projection ∧ NesReview.runFrame_steps
end NesReview.S05
```
Written: in the second sentence, say "running it cycle by cycle, in the cycle model and in the clocked core the console runs (flat memory, interrupt lines idle)", and replace the JSR sentence with "This holds for subroutine calls too, even when the call's pushes overwrite its own operand."
Status: `core_runs_microStep` is left as `sorry`; evaluation on all 256 opcodes from 3 states found 0 failures (shard-01). The other conjuncts are proved. It kills M-core. Joining `coreRun` on the console's bus data to flat memory still needs a data-agreement lemma [A]. The same-named proof must change.

**`instruction_bytes_decode_as_documented`** (was `instruction_decoding`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S09
open Nes Nes.Cpu
def T_CPU_3_jam_bytes : Prop := ∀ i : Fin 256, (decodeFin i).instr = .JAM ↔
 i.val ∈ [0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2]
def T_CPU_3_halt_uop : Prop :=
 ∀ op : UInt8, MicroOp.jamHalt ∈ (uops op).toList ↔ (decode op).instr = .JAM
def T_CPU_3_pos_inv : Prop := ∀ (ms : MicroState) (v : UInt8),
 ms.pos.toNat ≤ (uops ms.op).size → (ms.complete v).pos.toNat ≤ (uops (ms.complete v).op).size
def T_CPU_3_halt_jam : Prop := ∀ (ms : MicroState) (v : UInt8), ms.cpu.halted = false →
 ms.pos.toNat ≤ (uops ms.op).size → (ms.complete v).cpu.halted = true → (decode ms.op).instr = .JAM
def T_CPU_3_halt_does : Prop := ∀ (ms : MicroState) (v : UInt8),
 ms.pos ≠ 0 → ms.curOp = .jamHalt → (ms.complete v).cpu.halted = true
def instruction_decoding : Prop := NesSpec.instruction_decoding ∧ T_CPU_3_jam_bytes ∧
 T_CPU_3_halt_uop ∧ T_CPU_3_pos_inv ∧ T_CPU_3_halt_jam ∧ T_CPU_3_halt_does
end NesReview.S09
```
Status: the parts are proved with the standard axioms (`decide +kernel`, case analysis; shard-02). They kill M09e. `MicroState.complete` is what `Core.complete` calls every cycle; that hop is by code reading. The English is unchanged; the same-named proof must change.

**`addresses_and_cycle_counts_as_documented`** (was `addressing_and_cycles`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S11
open Nes Nes.Cpu
def T_CPU_5_resolve_zp : Prop := ∀ (s : State) (m : Mem),
 resolve s m .zpx = (zpIndexed (m.read (s.pc + 1)) s.x, false) ∧
 resolve s m .zpy = (zpIndexed (m.read (s.pc + 1)) s.y, false) ∧
 resolve s m .indx = (zpPtr m (m.read (s.pc + 1) + s.x), false)
def T_CPU_5_resolve_rel : Prop := ∀ (s : State) (m : Mem),
 (resolve s m .rel).1 = branchTarget (s.pc + 2) (m.read (s.pc + 1)) ∧
 ((resolve s m .rel).2 = true ↔ (resolve s m .rel).1.toNat / 256 ≠ (s.pc + 2).toNat / 256)
def T_CPU_5_step_branch_pc : Prop := ∀ (s : State) (m : Mem), s.halted = false →
 (decode (m.read s.pc)).mode = .rel →
 (step s m).1.pc = if branchCond s (decode (m.read s.pc)).instr
 then branchTarget (s.pc + 2) (m.read (s.pc + 1)) else s.pc + 2
def T_CPU_5_micro_zp : Prop :=
 (∀ (ms : MicroState) (v : UInt8),
 (ms.exec .zpIndexX v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.x ∧
 (ms.exec .zpIndexY v).addr = zpIndexed (UInt16.lo ms.addr) ms.cpu.y) ∧
 (∀ (ms : MicroState), ms.pos ≠ 0 → (ms.curOp = .ptrHi ∨ ms.curOp = .ptrHiY) →
 ms.busOp = .read (zpIndexed (UInt16.lo ms.addr) 1))
def T_CPU_5_micro_abs : Prop := ∀ (ms : MicroState) (v : UInt8),
 ((ms.exec .fetchHiX v).addr, (ms.exec .fetchHiX v).crossed) = absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.x ∧
 ((ms.exec .fetchHiY v).addr, (ms.exec .fetchHiY v).crossed) = absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y ∧
 ((ms.exec .ptrHiY v).addr, (ms.exec .ptrHiY v).crossed) = absIndexed (UInt16.ofLoHi ms.data v) ms.cpu.y
def T_CPU_5_micro_branch : Prop :=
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
def addressing_and_cycles : Prop :=
 NesSpec.addressing_and_cycles ∧ NesSpec.T_CPU_5_pageCross ∧ T_CPU_5_resolve_zp ∧
 T_CPU_5_resolve_rel ∧ T_CPU_5_step_branch_pc ∧ T_CPU_5_micro_zp ∧ T_CPU_5_micro_abs ∧
 T_CPU_5_micro_branch
end NesReview.S11
```
Status: all parts are proved with the standard axioms (shard-02). They kill M1, M2, M3, M5 and M6 and three cycle-level mutants. The whole branch sequence equal to `step` is not covered (gap). The same-named proof must change.

**`stack_pull_returns_pushed_byte`** (was `stack_push_pull`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S12
open Nes Nes.Cpu
/-- PHA;PLA on the clocked core the console runs (flat memory, idle lines). -/
def T_CPU_6_pha_pla_core : Prop :=
 ∀ (c : Core) (m : Mem), c.ms.pos = 0 → c.ms.intPending = false → c.ms.cpu.halted = false →
 m.read c.ms.cpu.pc = 0x48 → m.read (c.ms.cpu.pc + 1) = 0x68 →
 c.ms.cpu.pc + 1 ≠ Proofs.stackAddr c.ms.cpu.sp →
 c.ints.resetPending = false → c.ints.nmiPending = false →
 let s := c.ms.cpu
 let r := Core.runCycles 7 c Core.idle m
 r.1.ms.pos = 0 ∧ r.1.ms.intPending = false ∧
 r.1.ms.cpu = ({ s with pc := s.pc + 2 }).setZN s.a ∧
 r.2 = m.write (Proofs.stackAddr s.sp) s.a
def stack_push_pull : Prop := NesSpec.stack_push_pull ∧ T_CPU_6_pha_pla_core
end NesReview.S12
```
Written: add "(… in 7 cycles, when no interrupt is pending or arrives meanwhile)".
Status: proved with the standard axioms (shard-03); kills M12d. It is stated on flat memory, so transfer to the console needs a data-agreement hypothesis [A]. The same-named proof must change.

**`pending_nmi_takes_over_interrupt_vector`** (was `nmi_hijack`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S14
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- An IRQ sequence with the NMI edge in cycle `j`: hijacked to $FFFA (NMI consumed) for
`j ≤ 4`, else $FFFE with the NMI still pending for `5 ≤ j ≤ 7`. -/
def T_CPU_7_hijack_irq : Prop :=
 ∀ (c : Core) (irq : Nat → Bool) (m : Mem) (j : Nat), c.ms.pos = 0 → c.ms.intPending = true →
 c.ms.suppressWrites = false → c.kind = .irq → c.ints.nmiPending = false →
 c.ints.nmiPrev = false → c.ints.pollNmi = false → c.ints.pollIrq = false →
 c.ints.resetPending = false → 1 ≤ j →
 let s := c.ms.cpu
 let m' := entryMem s m (s.p ||| 0x20)
 let v : UInt16 := if j ≤ 4 then 0xFFFA else 0xFFFE
 let r := runSched 7 (hjNmiFrom j irq) c m
 r.2 = m' ∧ r.1.ms.pos = 0 ∧
 r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read v) (m'.read (v + 1))) ∧
 r.1.ints.nmiPending = decide (5 ≤ j ∧ j ≤ 7)
def nmi_hijack : Prop :=
 NesSpec.Parts.nmi_hijack.T_CPU_7_hijack_decision ∧
 NesSpec.T_CPU_7_hijack ∧ NesSpec.T_CPU_7_hijack_mid ∧
 NesSpec.Parts.nmi_hijack.T_CPU_7_hijack_late ∧ T_CPU_7_hijack_irq ∧
 NesSpec.T_CPU_7_brk ∧ NesSpec.T_CPU_7_entry ∧
 NesSpec.Parts.nmi_hijack.T_CPU_7_entry_irq
end NesReview.S14
```
Status: proved with the standard axioms (shard-03, from the repo lemma `lat_irq_from` and existing secondaries); kills M14a, M14c and M14d. It is stated on flat memory [A for the console]. The same-named proof must change.

**`frames_have_console_timing`** (was `frame_timing`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S26
open Nes.Ppu Nes.Ppu.State
/-- `n` dots of the picture chip the console runs (`Nes.Ppu.dot`). -/
def dots (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) : Nat → State → State
 | 0, s => s
 | n + 1, s => dots rd pr n (Nes.Ppu.dot rd pr s)
def T_PPU_1_frame_dots_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 0 → (s.frameOdd = false ∨ s.rendering = false) →
 (dots rd pr 89342 s).dot = 0 ∧ (dots rd pr 89342 s).scanline = 0 ∧
 (dots rd pr 89342 s).frameOdd = !s.frameOdd
def T_PPU_1_odd_frame_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 0 → s.frameOdd = true → s.rendering = true →
 (dots rd pr 89341 s).dot = 0 ∧ (dots rd pr 89341 s).scanline = 0 ∧
 (dots rd pr 89341 s).frameOdd = false
def T_PPU_1_vblank_set_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 241 → s.suppressVbl = false →
 (Nes.Ppu.dot rd pr s).scanline = 241 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
 (Nes.Ppu.dot rd pr s).vblank = true ∧ (Nes.Ppu.dot rd pr s).frameReady = true ∧
 (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable
def T_PPU_1_vblank_clear_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 261 →
 (Nes.Ppu.dot rd pr s).scanline = 261 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
 (Nes.Ppu.dot rd pr s).vblank = false ∧ (Nes.Ppu.dot rd pr s).spr0Hit = false ∧
 (Nes.Ppu.dot rd pr s).sprOverflow = false ∧ (Nes.Ppu.dot rd pr s).nmiLine = false
def frame_timing : Prop :=
 T_PPU_1_frame_dots_dot ∧ T_PPU_1_odd_frame_dot ∧ T_PPU_1_vblank_set_dot ∧
 T_PPU_1_vblank_clear_dot ∧ NesSpec.Parts.frame_timing.T_PPU_1_cpu_cycles ∧
 NesSpec.Parts.frame_timing.T_PPU_1_frame_rate
end NesReview.S26
```
Written: "Frames of the picture chip have the real console's timing: 89342 picture dots (one fewer on odd frames when rendering is on), which at three dots per processor cycle is 29780 2/3 processor cycles, about 60.0988 frames per second (both computed from the dot count, not measured); the end-of-frame flag is set at line 241 and cleared, with the sprite flags, at line 261." Scope: the picture chip alone; three dots per cycle comes from the `clocks_and_frames` replacement.
Status: the four `_dot` parts are proved with the standard axioms by simulation against the repo's `tick` theorems (shard-05). They kill DM1 and DM2. The same-named proof must change.

**`frame_end_interrupt_fires_as_on_chip`** (was `frame_end_interrupt`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S28
open Nes.Ppu Nes.Ppu.State
def T_PPU_5_nmi_at_vblank_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 241 → s.suppressVbl = false →
 (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable ∧ (Nes.Ppu.dot rd pr s).vblank = true
def T_PPU_5_suppress_dot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.dot = 0 → s.scanline = 241 → ∀ k, k ≤ 6821 →
 (NesReview.S26.dots rd pr k (s.readStatus).1).vblank = false ∧
 (NesReview.S26.dots rd pr k (s.readStatus).1).nmiLine = false
def T_PPU_5_enable_exact : Prop := ∀ (s : State) (d : UInt8),
 (s.cpuWrite 0x2000 d).1.nmiLine = ((d &&& 0x80 != 0) && s.vblank)
def frame_end_interrupt : Prop :=
 T_PPU_5_nmi_at_vblank_dot ∧ NesSpec.Parts.frame_end_interrupt.T_PPU_5_toggle ∧
 NesSpec.Parts.frame_end_interrupt.T_PPU_5_retrigger_cpuWrite ∧ T_PPU_5_suppress_dot ∧
 T_PPU_5_enable_exact
end NesReview.S28
```
Written: "The picture chip's end-of-frame interrupt behaves as on the real chip: it fires when the end-of-frame period starts if the game enabled it; enabling it while the end-of-frame flag is still set fires it at once; it is off whenever that flag is clear or the interrupt is disabled; and reading the status register one dot before the period suppresses it for that frame."
Status: proved with the standard axioms (shard-05). Kills DM2 (`nmi_at_vblank_dot`, `suppress_dot`) and the mid-frame NMI (`enable_exact`). The hop from `Nes.cpuWrite` to the picture chip's `cpuWrite` is by code reading. The same-named proof must change.

**`controller_reads_return_buttons_in_order`** (was `controllers`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S21
open Nes.System Nes.System.Proofs Nes.Input
def controllers_bus : Prop :=
 ∀ (n : Nes),
 ((n.cpuRead 0x4016).1 = { n with pads := (n.pads.read .p1).1 } ∧
 (n.cpuRead 0x4016).2 &&& 1 = (n.pads.read .p1).2) ∧
 ((n.cpuRead 0x4017).1 = { n with pads := (n.pads.read .p2).1 } ∧
 (n.cpuRead 0x4017).2 &&& 1 = (n.pads.read .p2).2) ∧
 (∀ v, n.cpuWrite 0x4016 v = { n with pads := n.pads.write4016 v })
def portAddr : Port → UInt16 | .p1 => 0x4016 | .p2 => 0x4017
def controllers_step : Prop :=
 ∀ (n : Nes) (port : Port), n.dma.active = false → n.dmcBusy = false →
 n.cpu.busOp = .read (portAddr port) →
 (Nes.stepCycle n).pads = (n.pads.read port).1 ∧ (cycleData n) &&& 1 = (n.pads.read port).2
def controllers_step_write : Prop :=
 ∀ (n : Nes) (v : UInt8), n.dma.active = false → n.dmcBusy = false →
 n.cpu.busOp = .write 0x4016 v → (Nes.stepCycle n).pads = n.pads.write4016 v
def controllers : Prop := NesSpec.controllers ∧ controllers_bus ∧ controllers_step ∧
 controllers_step_write ∧ NesReview.runFrame_steps
end NesReview.S21
```
Status: proved with the standard axioms (shard-04, and `runFrame_steps` here); kills the bus mutants B1–B3. The English is unchanged; the same-named proof must change.

**`frame_sequencer_clocks_on_documented_cycles`** (was `frame_sequencer`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S31
open Nes.Apu Nes.Apu.FrameCounter
def write_bits : Prop := ∀ (fc : FrameCounter) (v : UInt8) (odd : Bool),
 (write4017 fc v odd).mode5 = (v &&& 0x80 != 0) ∧
 (write4017 fc v odd).inhibit = (v &&& 0x40 != 0) ∧
 (write4017 fc v odd).irq = (fc.irq && !(v &&& 0x40 != 0))
def units_clocked : Prop :=
 ∀ a : Nes.Apu.Apu, a.haltMask = 0 → a.loadMask = 0 →
 let ev := a.fc.tick.2
 let q := ev &&& evQuarter != 0
 let h := ev &&& evHalf != 0
 a.tick.fc = a.fc.tick.1 ∧
 a.tick.p1.env = (if q then a.p1.env.quarterFrame else a.p1.env) ∧
 a.tick.p2.env = (if q then a.p2.env.quarterFrame else a.p2.env) ∧
 a.tick.noise.env = (if q then a.noise.env.quarterFrame else a.noise.env) ∧
 a.tick.p1.len = (if h then a.p1.len.halfFrame else a.p1.len) ∧
 a.tick.p2.len = (if h then a.p2.len.halfFrame else a.p2.len) ∧
 a.tick.tri.len = (if h then a.tri.len.halfFrame else a.tri.len) ∧
 a.tick.noise.len = (if h then a.noise.len.halfFrame else a.noise.len)
def console_registers : Prop :=
 (∀ n : Nes.System.Nes, (n.cpuRead 0x4015).1.apu.fc.irq = false) ∧
 (∀ (n : Nes.System.Nes) (v : UInt8),
 (n.cpuWrite 0x4017 v).apu.fc = n.apu.fc.write4017 v (!n.clkOdd))
def frame_sequencer : Prop :=
 NesSpec.frame_sequencer ∧ write_bits ∧ units_clocked ∧ console_registers
end NesReview.S31
```
Written: add "…restarts 3 or 4 cycles after the mode register is written (the console passes the write cycle's inverted parity); the inhibit bit written to $4017 is kept and stops the interrupt; and reading $4015 on the console bus clears it."
Status: proved with the standard axioms (shard-06); kills S1, and by argument the `Apu.tick` swap and the $4015 no-clear. The triangle's linear counter and the sweeps are not in `units_clocked`. The same-named proof must change.

**`arithmetic_is_correct`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S07
open Nes.Cpu.Alu
def T_CPU_2_rol : Prop := ∀ (v : UInt8) (c : Bool),
 (spec.rol v c).r.toNat = (2 * v.toNat + c.toNat) % 256 ∧ (spec.rol v c).c = v.toNat.testBit 7
def T_CPU_2_ror : Prop := ∀ (v : UInt8) (c : Bool),
 (spec.ror v c).r.toNat = v.toNat / 2 + 128 * c.toNat ∧ (spec.ror v c).c = v.toNat.testBit 0
def arithmetic_is_correct : Prop := NesSpec.arithmetic_is_correct ∧ T_CPU_2_rol ∧ T_CPU_2_ror
end NesReview.S07
```
Status: proved by `decide` (shard-02); kills M07a and M07b. The English is unchanged; the same-named proof must add two conjuncts.

**`sound_levels_in_range`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S04
def sound_levels_in_range : Prop :=
 NesSpec.Parts.sound_levels_in_range.dmc_output_bounds ∧
 NesSpec.Parts.sound_levels_in_range.T_APU_2_bounds ∧
 NesReview.sample_formula ∧ NesReview.sample_wiring ∧
 NesSpec.Parts.mixing.T_APU_2_pulseTable_err ∧ NesSpec.Parts.mixing.T_APU_2_tndTable_err
end NesReview.S04
```
Written: add "…and the mixer the emulator runs, for any channel levels, outputs the sum of the two table entries its levels select, capped at full scale: it saturates, never wraps."
Status: proved with the standard axioms (shard-01). It kills the wrapping mixer and a dropped sample channel. It stops at `Apu.sample`; the downsampler and the WAV/PCM output are gaps. The same-named proof must change.

**`mixing_levels_follow_documented_formula`** (was `mixing`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S33
open Nes.Apu
def runtime_tables : Prop :=
 pulseTable.toList.map UInt16.toNat = pulseLevels ∧ tndTable.toList.map UInt16.toNat = tndLevels
def sample_monotone : Prop :=
 (∀ p1 p1' p2 t n d : UInt8, p1 ≤ p1' → p1' < 16 → mixSample p1 p2 t n d ≤ mixSample p1' p2 t n d) ∧
 (∀ p1 p2 p2' t n d : UInt8, p2 ≤ p2' → p2' < 16 → mixSample p1 p2 t n d ≤ mixSample p1 p2' t n d) ∧
 (∀ p1 p2 t t' n d : UInt8, t ≤ t' → t' < 16 → mixSample p1 p2 t n d ≤ mixSample p1 p2 t' n d) ∧
 (∀ p1 p2 t n n' d : UInt8, n ≤ n' → n' < 16 → mixSample p1 p2 t n d ≤ mixSample p1 p2 t n' d) ∧
 (∀ p1 p2 t n d d' : UInt8, d ≤ d' → d' < 128 → mixSample p1 p2 t n d ≤ mixSample p1 p2 t n d')
def sample_error : Prop :=
 ∀ p1 p2 t n d : UInt8, p1 < 16 → p2 < 16 → t < 16 → n < 16 → d < 128 →
 mix p1.toNat p2.toNat t.toNat n.toNat d.toNat ≤
 frac (mixSample p1 p2 t n d).toNat 65535 + frac 1 131070 + frac 13 1000 ∧
 frac (mixSample p1 p2 t n d).toNat 65535 ≤
 mix p1.toNat p2.toNat t.toNat n.toNat d.toNat + frac 1 131070 + frac 13 1000
def mixing : Prop := NesSpec.mixing ∧ runtime_tables ∧ NesReview.sample_formula ∧
 sample_monotone ∧ NesReview.sample_wiring ∧ sample_error
end NesReview.S33
```
Written: "Mixing the channels follows the documented formula: the emulator's output sample is the saturated sum of its two mixing tables, turning any channel up (within its hardware range) never makes that sample quieter, the tables match the exact formula to within half a 16-bit step for the tone channels and 0.013 for the others, and each output sample is within 0.013 + half a step of the exact formula."
Status: all conjuncts but `sample_error` are proved with the standard axioms (shard-06). `sample_error` is left as `sorry`; exhaustive evaluation over all 31 × 32768 inputs found 0 violations (worst error 0.012964). `sample_monotone` kills the wrapping mixer. The same-named proof must change.

**`memory_map_mirrors_as_on_console`** (was `mirrored_addresses`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S22
open Nes Nes.Bus Nes.System
def T_BUS_1_ram_bus : Prop :=
 (∀ (a : UInt16), (ramIndex a).val = a.toNat % 2048) ∧
 ∀ (n : Nes) (a : UInt16), a < 0x2000 →
 (n.cpuRead a).1 = n ∧ (n.cpuRead a).2 = n.ram[(ramIndex a).val]'(fin_lt_size n.ram_size _) ∧
 ∀ v, (n.cpuWrite a v).ram = n.ram.set (ramIndex a).val v (fin_lt_size n.ram_size _)
def T_BUS_1_ppuReg_bus : Prop :=
 ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
 n.cpuRead a = n.cpuRead (0x2000 + a % 8) ∧ ∀ v, n.cpuWrite a v = n.cpuWrite (0x2000 + a % 8) v
def T_BUS_1_ppuReg_select : Prop :=
 (∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
 n.cpuRead a =
 (let rd := Ppu.State.read2007At n.clkCpu (fun a => Nes.ppuPeek n.cart n.ciram n.ciram_size a)
 (fun i => Nes.palPeek n.pal n.pal_size i)
 let (ppu, v) := n.ppu.cpuRead rd a
 ({ n with ppu }, v))) ∧
 (∀ (rd : Ppu.State → Ppu.State × UInt8) (s : Ppu.State) (a : UInt16),
 s.cpuRead rd a = match a.toNat % 8 with
 | 2 => s.readStatus | 4 => s.readOamData | 7 => rd s | _ => (s, s.ioLatch)) ∧
 (∀ (s : Ppu.State) (a : UInt16) (d : UInt8),
 s.cpuWrite a d = (let s := { s with ioLatch := d }
 match a.toNat % 8 with
 | 0 => (s.writeCtrl d, none) | 1 => (s.writeMask d, none) | 3 => (s.writeOamAddr d, none)
 | 4 => (s.writeOamData d, none) | 5 => (s.writeScroll d, none) | 6 => (s.writeAddr d, none)
 | 7 => let (s, wr) := s.writeData d; (s, some wr)
 | _ => (s, none)))
def T_BUS_1_ppu_bus_wrap : Prop :=
 ∀ (n : Nes) (a : UInt16),
 Nes.ppuPeek n.cart n.ciram n.ciram_size (a + 0x4000) = Nes.ppuPeek n.cart n.ciram n.ciram_size a ∧
 ∀ v, n.ppuPoke (a + 0x4000) v = n.ppuPoke a v
def T_BUS_1_nametable_bus : Prop :=
 ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x3F00 →
 Nes.ppuPeek n.cart n.ciram n.ciram_size a =
 n.ciram[(ciramIndex n.cart.mirroring a).val]'(fin_lt_size n.ciram_size _) ∧
 ∀ v, (n.ppuPoke a v).ciram =
 n.ciram.set (ciramIndex n.cart.mirroring a).val v (fin_lt_size n.ciram_size _)
def T_BUS_1_palette_index : Prop :=
 ∀ (a : UInt16), (paletteIndex a).val =
 if a.toNat % 4 = 0 ∧ 16 ≤ a.toNat % 32 then a.toNat % 32 - 16 else a.toNat % 32
def T_BUS_1_palette_bus : Prop :=
 (∀ (n : Nes) (a : UInt16) (v : UInt8), 0x3F00 ≤ a → a < 0x4000 →
 (n.ppuPoke a v).pal = n.pal.set (paletteIndex a).val (v &&& 0x3F) (fin_lt_size n.pal_size _)) ∧
 (∀ (pal : ByteArray) (h : pal.size = 32) (i : UInt8),
 Nes.palPeek pal h i = pal[(paletteIndex i.toUInt16).val]'(fin_lt_size h _))
def T_BUS_1_fourScreen_as_vertical : Prop :=
 ∀ (a : UInt16), ciramIndex .fourScreen a = ciramIndex .vertical a
def mirrored_addresses : Prop := NesSpec.mirrored_addresses ∧ T_BUS_1_ram_bus ∧
 T_BUS_1_ppuReg_bus ∧ T_BUS_1_ppuReg_select ∧ T_BUS_1_ppu_bus_wrap ∧ T_BUS_1_nametable_bus ∧
 T_BUS_1_palette_index ∧ T_BUS_1_palette_bus ∧ T_BUS_1_fourScreen_as_vertical
end NesReview.S22
```
Written: "The console's memory map repeats exactly where the real one does, on the processor's and the picture chip's buses: the 2 KB work memory every 2 KB, the picture chip's 8 registers every 8 bytes, the video address space every 16 KB, the palette every 32 bytes (only $3F10/$3F14/$3F18/$3F1C share the cells of $3F00/$3F04/$3F08/$3F0C), $3000-$3EFF repeats $2000-$2EFF, and the background screens according to the cartridge's horizontal, vertical or single-screen mirroring setting. Four-screen cartridges are not supported: their background screens are mapped as with vertical mirroring."
Status: proved with the standard axioms (shard-04); kills M2–M6. The bus functions are one hop below `stepCycle` (code reading). The same-named proof must add eight conjuncts.

**`mmc1_loads_registers_one_bit_per_write`** (was `mmc1_chip`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S24
open Nes.Cart Nes.Cart.Mmc1
def T_CART_3_commit_frame : Prop :=
 ∀ (rom : Rom) (s : State) (h₀ : s.shift = 0) (hc : s.count = 0) (a₁ a₂ a₃ a₄ a₅ : UInt16)
 (v₁ v₂ v₃ v₄ v₅ : UInt8) (ha₁ : 0x8000 ≤ a₁) (ha₂ : 0x8000 ≤ a₂) (ha₃ : 0x8000 ≤ a₃)
 (ha₄ : 0x8000 ≤ a₄) (ha₅ : 0x8000 ≤ a₅) (h₁ : v₁ &&& 0x80 = 0) (h₂ : v₂ &&& 0x80 = 0)
 (h₃ : v₃ &&& 0x80 = 0) (h₄ : v₄ &&& 0x80 = 0) (h₅ : v₅ &&& 0x80 = 0) (j : UInt16),
 j < 4 → j ≠ regIdx a₅ →
 getReg (regWrite rom (regWrite rom (regWrite rom (regWrite rom (regWrite rom s a₁ v₁)
 a₂ v₂) a₃ v₃) a₄ v₄) a₅ v₅) j = getReg s j
def T_CART_3_reset_frame : Prop :=
 ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8), 0x8000 ≤ a → v &&& 0x80 ≠ 0 →
 (regWrite rom s a v).control = s.control ||| 0x0C ∧ (regWrite rom s a v).chr0 = s.chr0 ∧
 (regWrite rom s a v).chr1 = s.chr1 ∧ (regWrite rom s a v).prg = s.prg
/-- Timing bridge to what the console calls (`regWriteAt … n.clkCpu`). -/
def T_CART_3_timed : Prop :=
 (∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (c : UInt64), (c = 0 ∨ s.consecCycle ≠ c) →
 0x8000 ≤ a → regWriteAt rom s a v c = { regWrite rom s a v with consecCycle := c + 1 }) ∧
 (∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8) (c : UInt64), c ≠ 0 → s.consecCycle = c →
 0x8000 ≤ a → regWriteAt rom s a v c = { s with consecCycle := c + 1 })
def mmc1_chip : Prop :=
 NesSpec.mmc1_chip ∧ T_CART_3_commit_frame ∧ T_CART_3_reset_frame ∧ T_CART_3_timed
end NesReview.S24
```
Written: "The MMC1 cartridge chip loads its registers as on the real chip: five writes deliver five data bits, lowest first, into the register chosen by the last write, and change no other register; a write with bit 7 set resets the loading and selects program-bank mode 3, keeping the other control bits; a write on the processor cycle right after another one is ignored (only the first write of a read-modify-write instruction counts)."
Status: proved with the standard axioms (shard-05; `T_CART_3_timed` is the in-repo `regWriteAt_eq_regWrite`/`regWriteAt_consecutive`). It kills M1 (timing), and the frame conditions kill M2 and M3. The same-named proof must change.

**`mmc3_line_counter_follows_sharp_revision`** (was `mmc3_chip`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S25
open Nes.Cart Nes.Cart.Mmc3
def T_CART_4_reload : Prop := ∀ (s : State), a12Gap ≤ s.lowDots →
 (s.irqCounter = 0 ∨ s.irqReload = true) →
 ppuA12 true s = { s with lowDots := 0, irqCounter := s.irqLatch, irqReload := false,
 irqPending := s.irqPending || (s.irqLatch == 0 && s.irqEnabled) }
def T_CART_4_decrement : Prop := ∀ (s : State), a12Gap ≤ s.lowDots → s.irqCounter ≠ 0 →
 s.irqReload = false →
 ppuA12 true s = { s with lowDots := 0, irqCounter := s.irqCounter - 1,
 irqPending := s.irqPending || (s.irqCounter - 1 == 0 && s.irqEnabled) }
def T_CART_4_filter : Prop := ∀ (s : State), s.lowDots < a12Gap → ppuA12 true s = { s with lowDots := 0 }
def T_CART_4_enable : Prop := ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8),
 a &&& 0xE001 = 0xE001 → regWrite rom s a v = { s with irqEnabled := true }
def T_CART_4_latch : Prop := ∀ (rom : Rom) (s : State) (a : UInt16) (v : UInt8),
 a &&& 0xE001 = 0xC000 → regWrite rom s a v = { s with irqLatch := v }
def mmc3_chip : Prop := NesSpec.mmc3_chip ∧ T_CART_4_reload ∧ T_CART_4_decrement ∧
 T_CART_4_filter ∧ T_CART_4_enable ∧ T_CART_4_latch
end NesReview.S25
```
Written: "The MMC3 cartridge chip's scanline counter behaves as on the real chip: it counts rising edges of picture-chip address line A12 (ignoring an edge after fewer than 10 dots of A12 low), on each counted edge reloads from its latch if it is 0 or a reload was requested and otherwise decrements, raises its interrupt when it reaches 0 with interrupts enabled, and its control registers set the latch, request a reload, enable it, and disable-and-acknowledge it as documented."
Status: proved with the standard axioms (shard-05). It kills M1, and the enable and latch parts kill M2 and M3. The same-named proof must change.

**`sprite_search_picks_first_eight_on_line`** (was `sprite_selection`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S29
open Nes.Ppu Nes.Ppu.Proofs
/-- The in-repo PROOF theorem `T_PPU_3_ppuDot`, trimmed: 256 dots of the picture chip the
console runs select the sprites `evalSpec` names. -/
def T_PPU_3_ppuDot : Prop := ∀ (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State),
 s.rendering = true → s.scanline < 240 → s.dot = 0 → s.secOam.size = 32 →
 let spec := Sprites.evalSpec s.oam s.scanline.toNat (if s.sprTall then 16 else 8)
 spec.1.length ≤ 8 ∧
 (∀ k (hk : k < spec.1.length), ∀ b < 4,
 getByte (run (Nes.Ppu.dot rd pr) 256 s).secOam (4 * k + b) = getByte s.oam (4 * spec.1[k] + b)) ∧
 (run (Nes.Ppu.dot rd pr) 256 s).evalSec.toNat = 4 * spec.1.length ∧
 (run (Nes.Ppu.dot rd pr) 256 s).spr0Next = decide (0 ∈ spec.1) ∧
 (run (Nes.Ppu.dot rd pr) 256 s).sprOverflow = (s.sprOverflow || spec.2)
def sprite_selection : Prop := T_PPU_3_ppuDot ∧ NesSpec.Parts.sprite_selection.T_PPU_4_clear
end NesReview.S29
```
Written: "On each visible line with rendering enabled the picture chip selects the first eight sprites (in sprite-memory order) that cover the line, copies them to its line buffer, and sets the sprite-overflow flag exactly as the real chip's documented (buggy) search does; the sprite-0 hit flag is cleared at the start of each frame."
Status: it follows from the in-repo `T_PPU_3_ppuDot`, which is proved only with `bv_decide` (axioms `_native.bv_decide.ax_*`), so this replacement trusts the compiler until it is re-proved. It kills SM1. `run` must move from PROOF to SPEC. The same-named proof must change.

**`sample_channel_reads_its_length_then_stops`** (was `sample_channel`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S30
open Nes Nes.System Nes.Apu
def Ctx (n : Nes.System.Nes) : Prop :=
 n.resetLine = false ∧ n.dma.active = false ∧ n.dmcAlign = false
def stall_console : Prop :=
 ∀ (n : Nes.System.Nes) (a : UInt16), Ctx n → n.dmcLeft = 0 → n.apu.dmc.dmaRequest = true →
 n.cpu.busOp = .read a →
 let L := (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat
 (∀ j, j ≤ L → (Nes.runCycles j n).cpu = n.cpu) ∧
 (Nes.runCycles L n).dmcLeft = 0 ∧ (Nes.runCycles L n).dmcAlign = false ∧
 (Nes.runCycles L n).apu.dmc.bufferEmpty = false
def stall_waits_on_write : Prop :=
 ∀ (n : Nes.System.Nes) (a : UInt16) (v : UInt8), Ctx n → n.dmcLeft = 0 →
 n.apu.dmc.dmaRequest = true → n.cpu.busOp = .write a v → (Nes.stepCycle n).dmcLeft = 0
def request_rule : Prop :=
 ∀ d : Apu.Dmc, d.dmaRequest = (d.bufferEmpty && d.bytesRemaining != 0) ∧ d.dmaAddr = d.curAddr
def T_APU_3_stall_used : Prop :=
 Apu.Dmc.dmaStall true false false = 3 ∧ Apu.Dmc.dmaStall false false false = 4
def sample_channel : Prop :=
 NesSpec.Parts.sample_channel.T_APU_3_wrap ∧ NesSpec.Parts.sample_channel.T_APU_3_length ∧
 NesSpec.Parts.sample_channel.T_APU_3_loop ∧ NesSpec.Parts.sample_channel.T_APU_3_irq ∧
 T_APU_3_stall_used ∧ stall_console ∧ stall_waits_on_write ∧ request_rule ∧
 NesReview.runFrame_steps
end NesReview.S30
```
Written: "The sample (DMC) channel reads its sample as on the real chip: it reads exactly the programmed number of bytes, wraps its address from $FFFF to $8000, and restarts or stops (with an optional interrupt) at the end. Outside sprite-memory copies, each fetch freezes the processor for 3 cycles when it starts on a get cycle and 4 when it starts on a put cycle; a processor write is never interrupted (the fetch waits for the next read), and at the end of the pause the channel's sample buffer is full and the DMA unit is idle again."
Status: proved with the standard axioms (shard-06). It kills stalls that never start or never end; the overlap with a sprite copy is a gap. The same-named proof must change.

**`tone_and_noise_units_behave_as_documented`** (was `tone_and_noise_channels`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S32
open Nes.Apu Nes.Apu.Proofs
def length_load : Prop := ∀ (l : Length) (v : UInt8), (l.load true v).counter = lengthLoad (v >>> 3)
def length_dec : Prop :=
 ∀ (l : Length), l.halt = false → l.counter ≠ 0 → l.halfFrame.counter = l.counter - 1
def envelope_clock : Prop :=
 (∀ e : Envelope, e.start = true → e.quarterFrame.decay = 15) ∧
 (∀ e : Envelope, e.start = false → e.divider = 0 →
 e.quarterFrame.decay = Envelope.nextDecay e.decay e.loop)
def sweep_silences : Prop := ∀ p : Pulse, p.sweep.muted p.ones p.period = true → p.output = 0
def channel_negate_mode : Prop :=
 Apu.powerOn.p1.ones = true ∧ Apu.powerOn.p2.ones = false ∧
 (∀ a : Apu, a.tick.p1.ones = a.p1.ones ∧ a.tick.p2.ones = a.p2.ones) ∧
 (∀ (a : Apu) (addr : UInt16) (v : UInt8) (odd : Bool),
 (a.write addr v odd).p1.ones = a.p1.ones ∧ (a.write addr v odd).p2.ones = a.p2.ones) ∧
 (∀ a : Apu, a.reset.p1.ones = a.p1.ones ∧ a.reset.p2.ones = a.p2.ones)
def noise_uses_mode : Prop := ∀ n : Noise, n.timer = 0 → n.tick.lfsr = lfsrStep n.mode n.lfsr
def tone_and_noise_channels : Prop := NesSpec.tone_and_noise_channels ∧ length_load ∧
 length_dec ∧ envelope_clock ∧ sweep_silences ∧ channel_negate_mode ∧ noise_uses_mode
end NesReview.S32
```
Written: "The tone and noise channels' building blocks work as documented: note lengths come from the documented table (indexed by bits 7–3 of the length write) and halted lengths do not count down while others count down by one; a started volume envelope begins at 15 and counts down, then loops or stops; a channel whose sweep unit finds its note out of range is silent; the first tone channel sweeps down in ones' complement and the second in two's complement, as on the real chip; and the noise generator, in its long mode, repeats only after 32767 steps."
Status: proved with the standard axioms (shard-06; `length_dec` and the envelope start are also in-repo). It kills O1–O3, O5 and T1, and O4 with "in long mode". The same-named proof must change.

**`nmi_stays_pending_until_served`** (was `nmi_latency`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S15
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.System Nes.System.Proofs
/-- One cycle of the clocked core keeps a seen NMI edge pending until its vector is fetched. -/
def T_CPU_7_nmi_held : Prop := ∀ (c : Core) (l : IntLines) (v : UInt8),
 ((c.ints.nmiPrev = false ∧ l.nmi = true) ∨
 (c.ints.nmiPending = true ∧ ¬ (c.ms.pos ≠ 0 ∧ c.kind.isSeq = true ∧ c.cyc + 1 = 5))) →
 (c.complete l v).ints.nmiPending = true
/-- The same inside the console (reset line off, no sprite copy, no sample fetch). -/
def T_CPU_7_nmi_held_console : Prop := ∀ (n : Nes.System.Nes) (k : Nat), n.resetLine = false →
 (∀ i, i < k → (Nes.runCycles i n).dma.active = false) →
 (∀ i, i < k → (Nes.runCycles i n).dmcBusy = false) → n.cpu.ints.nmiPending = true →
 (∀ j < k, ¬ ((Nes.runCycles j n).cpu.ms.pos ≠ 0 ∧
 (Nes.runCycles j n).cpu.kind.isSeq = true ∧ (Nes.runCycles j n).cpu.cyc + 1 = 5)) →
 (Nes.runCycles k n).cpu.ints.nmiPending = true
def nmi_latency : Prop :=
 NesSpec.Parts.nmi_latency.T_CPU_7_nmi_latch ∧ T_CPU_7_nmi_held ∧ T_CPU_7_nmi_held_console ∧
 NesSpec.T_CPU_7_nmi_latency_edge ∧ NesSpec.Parts.nmi_latency.T_CPU_7_nmi_latency_edge_irq ∧
 NesReview.runFrame_steps
end NesReview.S15
```
Status: proved with the standard axioms (shard-03; the console form via `T_SYS_4_cpu_projection`); kills M15a. The console form assumes the reset line off and no DMA. The same-named proof must change.

**`masked_interrupt_requests_never_taken`** (was `interrupt_masking`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S13
open Nes Nes.Cpu Nes.Cpu.Proofs Nes.System Nes.System.Proofs
def T_CPU_7_irq_masked_any : Prop :=
 ∀ (ls : Nat → IntLines) (vs : Nat → UInt8) (c : Core) (k : Nat),
 c.ints.pollIrq = false → c.iBefore = true → c.kind ≠ .irq →
 (∀ j ≤ k, (coreRun ls vs c j).ms.cpu.i = true) →
 (coreRun ls vs c k).ints.pollIrq = false ∧ (coreRun ls vs c k).kind ≠ .irq
def T_CPU_7_irq_masked_console : Prop :=
 ∀ (n : Nes.System.Nes) (k : Nat), n.resetLine = false →
 (∀ i, i < k → (Nes.runCycles i n).dma.active = false) →
 (∀ i, i < k → (Nes.runCycles i n).dmcBusy = false) →
 n.cpu.ints.pollIrq = false → n.cpu.iBefore = true → n.cpu.kind ≠ .irq →
 (∀ j ≤ k, (Nes.runCycles j n).cpu.ms.cpu.i = true) →
 (Nes.runCycles k n).cpu.ints.pollIrq = false ∧ (Nes.runCycles k n).cpu.kind ≠ .irq
def interrupt_masking : Prop := NesSpec.interrupt_masking ∧ T_CPU_7_irq_masked_any ∧
 T_CPU_7_irq_masked_console ∧ NesReview.runFrame_steps
end NesReview.S13
```
Status: proved with the standard axioms (shard-03); kills M13c (evaluated). The English is unchanged; the same-named proof must add three conjuncts.

**`clocks_stay_in_step_and_count_frames`** (was `clocks_and_frames`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S16
open Nes.System Nes.Ppu.Proofs
/-- The picture chip moves exactly 3 dots per console cycle, wrapping at most once per frame. -/
def T_SYS_1_dots : Prop :=
 ∀ (n : Nes), Valid n.ppu →
 let l := fun (s : Nes.Ppu.State) => s.scanline.toNat * 341 + s.dot.toNat
 Valid (Nes.stepCycle n).ppu ∧
 ((l (Nes.stepCycle n).ppu = l n.ppu + 3 ∧ (Nes.stepCycle n).frame = n.frame) ∨
 (l (Nes.stepCycle n).ppu ≤ 2 ∧ (Nes.stepCycle n).frame = n.frame + 1))
def clocks_and_frames : Prop := NesSpec.clocks_and_frames ∧ T_SYS_1_dots ∧ NesReview.runFrame_steps
end NesReview.S16
```
Written: "The console's clocks start in step, and from a state whose picture-chip counters are in range they stay in step (three picture dots per processor cycle); …" (rest unchanged).
Status: `T_SYS_1_dots` is proved from the repo's `stepCycle_pos` (shard-03); kills M16a. The frames clause stays on `runFrames`, which is `setButtons` then `runFrame` per frame, as `nes run` does. Shard-03's bridge to a pure mirror of the CLI loop is optional: it reaches the shipped loop only once `runRom` calls the mirror. The same-named proof must change.

**`sprite_copy_finishes_in_513_or_514_cycles`** (was `sprite_memory_copy`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S19
open Nes.System Nes.System.Proofs
def sprite_memory_copy : Prop :=
 ∀ (n : Nes) (p : UInt8) (hp : p < 0x20) (hrst : n.resetLine = false)
 (hop : n.cpu.busOp = .write 0x4014 p) (hidle : n.dma.active = false) (hdmc : DmcIdle n),
 let L := if n.clock.cpuOdd then 514 else 513
 let n1 := Nes.stepCycle n
 let m := Nes.runCycles L n1
 (∀ j < L, (Nes.runCycles j n1).dma.active = true ∧ (Nes.runCycles j n1).cpu = n1.cpu) ∧
 m.dma.active = false ∧ m.cpu = n1.cpu ∧ DmcIdle m ∧ m.ram = n1.ram ∧
 m.ppu.oam = oamFill n1.ppu.oam n1.ppu.oamAddr
 (fun i => (n1.cpuRead (p.toUInt16 * 256 + i.toUInt16)).2) 256 ∧
 m.ppu.oamAddr = n1.ppu.oamAddr ∧
 m.clock = ticks L n1.clock ∧ m.clock.ppuDots = n1.clock.ppuDots + 3 * L.toUInt64
def sprite_memory_copy' : Prop := sprite_memory_copy ∧ NesReview.runFrame_steps
end NesReview.S19
```
Written: "When a game copies a page of work memory to sprite memory (by writing a page number below $20 to $4014), and no other copy is in progress, the reset line is off, the console is not reset during the copy and the sample channel is not playing a sample: the processor pauses for exactly 513 cycles (514 if the write was on an odd cycle) and then resumes; work memory is unchanged; the console's cycle counters advance by exactly that many cycles; and sprite memory holds the page's 256 bytes, written from the sprite-memory address (OAMADDR) onward and wrapping around, so that with OAMADDR = 0 it holds exactly that page. The sprite-memory address ends where it started."
Status: proved with the standard axioms (shard-04); kills M1, and K1 and K2 stay killed. The same-named proof must change.

**`cartridge_reads_stay_in_bounds`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S03
open Nes.Cart Nes.System
def cartridge_reads_stay_in_bounds : Prop :=
 (∀ (c : Cart) (a : UInt16) (ob : UInt8), 0x8000 ≤ a →
 c.cpuRead a ob = c.rom.prg[c.st.mapper.prgOffset c.rom a]) ∧
 (∀ (c : Cart) (a : UInt16) (hchr : c.rom.chr.size ≠ 0),
 c.ppuRead a = c.rom.chr[(c.st.mapper.chrOffset c.rom a).val]'
 (Rom.chrLen_of_ne_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt)) ∧
 (∀ (c : Cart) (a : UInt16) (hchr : c.rom.chr.size = 0),
 c.ppuRead a = c.st.chrRam[(c.st.mapper.chrOffset c.rom a).val]'
 (c.st.chrRam_size ▸ Rom.chrLen_of_eq_zero hchr ▸ (c.st.mapper.chrOffset c.rom a).isLt)) ∧
 NesReview.cart_bus ∧
 (∀ (rom : Rom) (s : Cnrom.State) (a : UInt16) (v : UInt8), 0x8000 ≤ a → ∀ k,
 rom.chrLen = 8192 * 2 ^ k → (Cnrom.regWrite rom s a v).bank.toNat < 2 ^ k)
end NesReview.S03
```
Status: proved with the standard axioms (shard-01). It kills M2, M3 stays killed, and the six `Fin.isLt` parts are dropped. It stops at `Nes.cpuRead`/`ppuPeek`, one hop below `stepCycle` (code reading; `T_SYS_4_step_cpu` and `runFrame_steps` would carry it, as in `cartridge_reads`). The English is unchanged; the same-named proof must change.

**`cartridge_reads_return_original_bytes`** (was `cartridge_reads`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S23
def cartridge_reads : Prop := NesSpec.cartridge_reads ∧ NesReview.cart_bus ∧
 NesSpec.T_SYS_4_step_cpu ∧ NesReview.runFrame_steps
end NesReview.S23
```
Written: "…on CNROM cartridges whose graphics data is a power-of-two number of 8 KB banks, the selected 8 KB graphics bank is read directly."
Status: proved with the standard axioms (shard-05, shard-01, the repo's `T_SYS_4_step_cpu`, and `runFrame_steps`); kills CM1. `T_SYS_4_step_cpu` says the CPU completes each cycle with `cycleData`, whose read case is the bus read stated here (by its Model definition). The same-named proof must add three conjuncts.

**`video_memory_reads_behave_as_on_chip`** (was `video_memory_reads`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S27
open Nes.System
def nes_cpuRead_2007 : Prop :=
 ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 → a &&& 7 = 7 →
 n.cpuRead a =
 ({ n with ppu := (Nes.Ppu.State.read2007At n.clkCpu
 (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
 (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).1 },
 (Nes.Ppu.State.read2007At n.clkCpu (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
 (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).2)
def video_memory_reads : Prop := NesSpec.video_memory_reads ∧ nes_cpuRead_2007 ∧
 NesSpec.T_SYS_4_step_cpu ∧ NesReview.runFrame_steps
end NesReview.S27
```
Written: "…the address advances by 1 or 32 (the real chip's different increment while rendering, and greyscale masking of palette reads, are not modelled)…"
Status: proved with the standard axioms (shard-05, the repo's `T_SYS_4_step_cpu`, and `runFrame_steps`); kills VM1 and VM2 (by evaluation). The byte the CPU receives reaches `stepCycle` through `T_SYS_4_step_cpu`; the read's effect on the picture chip's state is `stepCycle`'s body (code reading) [A]. The same-named proof must add three conjuncts.

**`game_cannot_change_its_cartridge`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S02
open Nes.System
def console_keeps_cartridge : Prop :=
 ∀ (n : Nes),
 (n.stepCycle.cart.rom = n.cart.rom ∧ n.stepCycle.cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
 (∀ k, (Nes.runCycles k n).cart.rom = n.cart.rom ∧
 (Nes.runCycles k n).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
 (∀ fuel, (n.runFrame fuel).cart.rom = n.cart.rom ∧
 (n.runFrame fuel).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
 (∀ ds fuel, (n.runFrameAudio ds fuel).1.cart = (n.runFrame fuel).cart) ∧
 n.reset.cart = n.cart ∧
 (∀ b1 b2, ({ n with pads := n.pads.setButtons b1 b2 } : Nes).cart = n.cart)
def game_cannot_change_its_cartridge : Prop :=
 NesSpec.game_cannot_change_its_cartridge ∧ console_keeps_cartridge
end NesReview.S02
```
Status: proved with the standard axioms (shard-01); kills M3. `Play.frame` (reset, `setButtons`, `runFrameAudio`) is covered through its parts by code reading, because `CODE.Play.Core` has no built module. The English is unchanged; the same-named proof must add one conjunct.

**`rejects_non_nes_files`** (CHANGE LEAN SPEC)
```lean
namespace NesReview.S01
open Nes.Cart
def rejects_non_nes_files : Prop :=
 ∀ (b : ByteArray) (hb : 4 ≤ b.size)
 (bad : ¬ (b[0] = 0x4E ∧ b[1] = 0x45 ∧ b[2] = 0x53 ∧ b[3] = 0x1A)),
 parse b = none ∧ ∀ c : Cart, Cart.load b ≠ .ok c
end NesReview.S01
```
Written: "A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected by the header parser and by the loader that `nes run` and the players use, so it is never loaded as a game."
Status: proved with the standard axioms (shard-01); kills M2. `Play.load` begins with `Cart.load` (code reading). The same-named proof must change (one `simp` line).

**`runs_are_determined_by_inputs`** (was `replay`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S18
open Nes.System
def replay : Prop :=
 NesSpec.Parts.replay.T_REF_4_prefix ∧ NesSpec.Parts.replay.T_REF_4_split ∧
 NesSpec.Parts.replay.T_REF_4_hashes ∧
 (∀ {α : Type} (obs : Nes → α) (n : Nes) (s : List (UInt8 × UInt8)),
 (Nes.runScript obs n s).1 = Nes.runFrames s.length (fun i => s.getD i (0, 0)) n)
end NesReview.S18
```
Status: proved (existing parts and the in-repo `runScript_eq_runFrames`, standard axioms). It drops the trivial `T_REF_4_replay` and `T_REF_4_script_state`. M18b (inputs never applied) survives until `T_REF_4_inputs_applied` is added; the CLI's own script-to-buttons step stays unstated. The same-named proof must change.

**`example_programs_are_correct`** (was `example_programs`) (CHANGE LEAN SPEC)
```lean
namespace NesReview.S35
open Nes Nes.Cpu Nes.Hoare Nes.Hoare.Examples
/-- `hb_code`, `hb_inv`, `hb_cnt` must move from PROOF to SPEC/NesSpec/Model. -/
def hb_region (cnt : Nat) (r : UInt8) : Prop :=
 Triple (fun s m => hb_inv s m ∧ s.a ≠ m.read 0x13 ∧ hb_cnt s = cnt - 1) 0xC5AC 0xC5BE
 (fun s m => hb_inv s m ∧ s.a = r ∧ hb_cnt s = cnt)
def example_programs : Prop := NesSpec.Parts.example_programs.ex_lda_sta ∧
 hb_region 0xA93 0 ∧ hb_region 0xBCE 1 ∧ hb_region 0xC98 2
end NesReview.S35
```
Written: "Example 6502 programs are proved correct on the processor model: a load-and-store program writes 5 to address $10, and the homebrew routine getTVSystem, entered at its counting loop just after the NMI with the count one below the NTSC, PAL or Dendy count, reaches its return with 0, 1 or 2 in A (the NMI wait itself is not modelled: the processor model has no interrupts)."
Status: proved from the in-repo `hb_measure`, but only with `bv_decide` axioms (`State.flags_setC`/`flags_setZN._native.bv_decide.ax_*`), so it trusts the compiler; to count, re-prove those two CODE lemmas without `bv_decide`. It kills H3. The same-named proof must change.

**`interrupt_lines_wired_as_on_console`** (was `interrupt_wiring`) (CHANGE WRITTEN SPEC)
```lean
namespace NesReview.S20
def interrupt_wiring : Prop := NesSpec.interrupt_wiring ∧ NesReview.runFrame_steps
end NesReview.S20
```
Written: "The interrupt lines are wired as on the console. In every cycle, the processor's interrupt request is on exactly when the cartridge or the sound chip (its frame sequencer or its sample channel) requests an interrupt, and its non-maskable interrupt is the picture chip's end-of-frame signal; both are taken from the console as it stands after that cycle's three picture dots and bus access. While the reset line is off and no sprite-memory copy or sample fetch is in progress, the processor inside the console takes exactly the steps of the stand-alone processor core, fed with those lines and the bytes on the console's bus. Suppose also that the processor starts an instruction with its interrupt detectors idle, the end-of-frame signal rises during the j-th cycle of that instruction and stays on, the interrupt request stays constant, every byte the processor reads equals what the stand-alone processor would read from a flat memory image updated by its own writes, and no stopping (JAM) instruction is fetched. Then, within 8 − (j − 1) + 15 cycles after cycle j − 1, the processor starts the handler whose address is stored at $FFFA, with interrupts masked."
Status: proved (the repo's proof and `runFrame_steps`, standard axioms). Shard-04 matched the written text against the five existing conjuncts in both directions. Under rule v2 the `runFrame_steps` conjunct is optional: the written text is the change, and the same-named proof may stay.

**`save_then_load_restores_state`** (was `save_states`) (CHANGE WRITTEN SPEC)
Written: "The save-state library functions are exact: `Nes.serialize` records every mutable part of the console (everything except the game image), and `Nes.deserialize`, given the same game image, rebuilds exactly the saved state. Two different states of the same game never give the same save data. The `nes` command and the players do not offer saving or loading, so this guarantees the library, not a feature of the shipped program."
Status: written only; the Lean and the same-named proof stay.

**`recorded_processor_tests_pass`** (was `reference_test_cases`) (ACCEPT WITH MINOR CHANGES)
Written: "31 recorded test cases from the public SingleStepTests suite (nes6502 v1, first case of each file except a taken, page-crossing BNE), covering loads, stores, arithmetic, logic, compares, shifts, increments and decrements, a branch, jumps, calls and returns, stack operations, BRK and RTI, flag and transfer instructions, two unofficial instructions and a stopping instruction, give exactly the recorded registers, the recorded memory cells and the recorded cycle count in the emulator's instruction-level processor model (`Cpu.step`), for every memory that holds the case's initial cells. Memory cells the case does not record are not checked."
Status: written only; the same-named proof is unaffected.

**`instruction_cycle_counts_match_formula`** (was `instruction_timing_table`) (ACCEPT WITH MINOR CHANGES)
Written: "For all 256 instruction bytes, the cycle count in the opcode table matches the documented formula (for the 12 stopping instructions, the 3 cycles the SingleStepTests data records), and the table marks the extra cycle for crossing a 256-byte page exactly on the reading instructions with an indexed address (absolute,X; absolute,Y; (zero page),Y)."
Status: written only; the same-named proof is unaffected.

## Proposed new specs
**`fast_add_subtract_matches_reference`** (fixes the most damaging gap). The fast addition and subtraction with carry that the emulator runs give exactly the same result, carry and overflow as their reference definitions for every input, and the emulator's zero/negative flag update sets the flags exactly as the reference flag update does.
```lean
namespace NesReview.New
open Nes.Cpu Nes.Cpu.Alu
def fast_add_subtract_matches_reference : Prop :=
 (∀ (a m : UInt8) (c : Bool), fast.adc a m c = spec.adc a m c) ∧
 (∀ (a m : UInt8) (c : Bool), fast.sbc a m c = spec.sbc a m c) ∧
 (∀ (p r : UInt8), Flags.ofByte (fast.nz p r) = spec.nz (Flags.ofByte p) r) ∧
 (∀ (s : State) (r : UInt8), (s.setZN r).p = fast.nz s.p r)
end NesReview.New
```
Status: type-checked; proved with the standard axioms by exhaustive `decide +kernel` (shard-02, `ADC_no_bvdecide.lean` in 109 s, `NZ_no_bvdecide.lean`) and `rfl`, without `bv_decide`; kills the carry-ignoring ADC/SBC.

**`core_runs_microStep` and branches.** Stated in the `cycle_model_matches_instruction_model` replacement. Also re-prove `T_REF_1_branch` without `bv_decide` and conjoin it, so branches reach the running processor. Status: `core_runs_microStep` is `sorry` (evaluation only); `T_REF_1_branch` is proved in the repo with `bv_decide`.

**`dmc_halt_condition`, `sample_bytes_in_order`.** The console halts the processor for the sample channel only while a sample byte is requested (buffer empty, bytes remaining) or its fetch or realignment is under way. A started sample is read from $C000 + 64·A, each fetch moves to the next address, and the fetched byte goes into the sample buffer.
```lean
namespace NesReview.New
open Nes.System
def dmc_halt_condition : Prop :=
 ∀ n : Nes, n.dmcBusy = true ↔
 (n.dmcLeft ≠ 0 ∨ n.dmcAlign = true ∨
 (n.apu.dmc.bufferEmpty = true ∧ n.apu.dmc.bytesRemaining ≠ 0))
def sample_bytes_in_order : Prop :=
 (∀ d : Nes.Apu.Dmc, d.bytesRemaining = 0 →
 (Nes.Apu.Dmc.setEnabled d true).curAddr = 0xC000 + d.addrReg.toUInt16 * 64) ∧
 (∀ (d : Nes.Apu.Dmc) (b : UInt8), d.bytesRemaining ≠ 0 → d.curAddr ≠ 0xFFFF →
 (d.loop = false ∨ d.bytesRemaining ≠ 1) →
 (Nes.Apu.Dmc.dmaComplete d b).curAddr = d.curAddr + 1) ∧
 (∀ (d : Nes.Apu.Dmc) (b : UInt8),
 (Nes.Apu.Dmc.dmaComplete d b).buffer = b ∧ (Nes.Apu.Dmc.dmaComplete d b).bufferEmpty = false)
end NesReview.New
```
Status: type-checked; both proved with the standard axioms (shard-04, shard-06); they kill the widened halt and the skipped-byte and wrong-start mutants. The 2-cycle overlap with a sprite copy is not written.

**`valid_files_load`.** A file made of a well-formed iNES 1.0 header without a trainer, for a supported board, followed by exactly the program and graphics data the header announces, is loaded, and the cartridge holds exactly that data.
```lean
namespace NesReview.New
open Nes.Cart
def valid_files_load : Prop :=
 ∀ (h : Header) (prg chr : ByteArray), h.WF → h.trainer = false → h.nes2 = false →
 prg.size = h.prgRomSize → 0 < prg.size → chr.size = h.chrRomSize →
 h.mapper ∈ [0, 1, 2, 3, 4, 7] →
 ∃ c : Cart, Cart.load (serialize h ++ prg ++ chr) = .ok c ∧ c.rom.prg = prg ∧ c.rom.chr = chr
end NesReview.New
```
Status: type-checked; left as `sorry` (it would build on `parse_serialize`, which is proved only with `bv_decide`); kills the reject-everything parser.

**`nrom_prg_linear`, `mmc3_reset_vector_bank`.** On NROM, a processor read of $8000 + i returns program byte i (modulo the program size). On MMC3 with a power-of-two number (at least 2) of 8 KB program banks, $E000–$FFFF always reads the last bank.
```lean
namespace NesReview.New
open Nes.Cart
def nrom_prg_linear : Prop :=
 ∀ (rom : Rom) (s : Nrom.State) (a : UInt16), 0x8000 ≤ a →
 (Nrom.prgOffset rom s a).val = (a.toNat - 0x8000) % rom.prg.size
def mmc3_reset_vector_bank : Prop :=
 ∀ (rom : Rom) (s : Mmc3.State) (a : UInt16) (k : Nat), 1 ≤ k → rom.prg.size = 8192 * 2 ^ k →
 0xE000 ≤ a → (Mmc3.prgOffset rom s a).val = rom.prg.size - 8192 + (a.toNat - 0xE000)
end NesReview.New
```
Status: type-checked; proved with the standard axioms (shard-05; the second is the in-repo `prgOffset_fixed_last`); they kill NM1, NM2 and GM1. The MMC1, UxROM and AxROM layouts are not written.

**`sweep_up`.** Sweeping up adds the shifted period.
```lean
namespace NesReview.New
def sweep_up : Prop :=
 ∀ (s : Nes.Apu.Sweep) (ones : Bool) (p : UInt16), s.negate = false →
 s.target ones p = p + (p >>> s.shift.toUInt16)
end NesReview.New
```
Status: type-checked; proved (shard-06, propext only); kills T2.

**`controller_writes`.** A write to $4016 with bit 0 clear while the latch is already released changes nothing, and releasing a held latch loads both controllers' current buttons.
```lean
namespace NesReview.New
open Nes.Input
def controller_writes : Prop :=
 (∀ (s : State) (v : UInt8), s.strobe = false → v &&& 1 = 0 → s.write4016 v = s) ∧
 (∀ (s : State) (v : UInt8), s.strobe = true → v &&& 1 = 0 →
 s.write4016 v = { s with strobe := false, p1 := { shift := s.live1 }, p2 := { shift := s.live2 } })
end NesReview.New
```
Status: type-checked; proved (shard-04); kills the controller mutants S1 and S2. A companion written spec for `--input` (letters `ABsSUDLR` set bits 0–7, `-` sets none) is true by evaluation but needs `CODE.Main`, which has no built module.

**`T_REF_4_inputs_applied`.** Each frame of a run starts with the controllers set from that frame's input.
```lean
namespace NesReview.New
open Nes.System
def T_REF_4_inputs_applied : Prop :=
 ∀ (k : Nat) (input : Nat → UInt8 × UInt8) (n : Nes),
 Nes.runFrames (k + 1) input n =
 ({ (Nes.runFrames k input n) with
 pads := (Nes.runFrames k input n).pads.setButtons (input k).1 (input k).2 }).runFrame
end NesReview.New
```
Status: type-checked; proved from `T_REF_4_split` (shard-03); kills M18b.
