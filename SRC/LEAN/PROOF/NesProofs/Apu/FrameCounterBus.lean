import PROOF.NesProofs.System.Clock

/-!
# `Nes.Apu.Proofs.FrameCounterBus` — the frame counter's registers and the units it clocks

* `fcBus_write_bits`: a `$4017` write stores bit 7 as the 5-step mode and bit 6 as the
  interrupt inhibit, and clears the interrupt flag exactly when bit 6 is set.
* `fcBus_units_clocked`: with no length write pending, one APU tick advances the frame counter
  by one tick, clocks the envelopes of both pulses and the noise on a quarter-frame event and
  the length counters of both pulses, the triangle and the noise on a half-frame event, and
  leaves them alone otherwise.
* `fcBus_console_registers`: a console read of `$4015` leaves the frame interrupt flag clear,
  and a console write to `$4017` is `write4017` with the inverted clock parity of the console.
* `fcBus_read_clears_in_step`: in a console clock step whose processor cycle reads `$4015`
  (no sprite-memory copy, no sample fetch), the flag is clear at the end of the step, also when
  that step's own frame-counter tick sets it (the APU ticks before the bus access).
-/

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.FrameCounter

/-- A `$4017` write stores the mode and inhibit bits and clears the flag when inhibiting. -/
theorem fcBus_write_bits : ∀ (fc : FrameCounter) (v : UInt8) (odd : Bool),
    (write4017 fc v odd).mode5 = (v &&& 0x80 != 0) ∧
    (write4017 fc v odd).inhibit = (v &&& 0x40 != 0) ∧
    (write4017 fc v odd).irq = (fc.irq && !(v &&& 0x40 != 0)) := by
  intro fc v odd
  exact ⟨rfl, rfl, rfl⟩

/-- The APU tick with the frame counter's event byte made explicit. -/
private theorem fcBus_tick_eq (a : Apu) (hh : a.haltMask = 0) (hl : a.loadMask = 0) :
    a.tick =
      { a with fc := a.fc.tick.1,
               p1 := (fun p => if a.fc.tick.2 &&& evHalf != 0 then p.halfFrame else p)
                 ((fun p => if a.fc.tick.2 &&& evQuarter != 0 then p.quarterFrame else p)
                   (if a.odd then a.p1.tick else a.p1)),
               p2 := (fun p => if a.fc.tick.2 &&& evHalf != 0 then p.halfFrame else p)
                 ((fun p => if a.fc.tick.2 &&& evQuarter != 0 then p.quarterFrame else p)
                   (if a.odd then a.p2.tick else a.p2)),
               tri := (fun t => if a.fc.tick.2 &&& evHalf != 0 then t.halfFrame else t)
                 ((fun t => if a.fc.tick.2 &&& evQuarter != 0 then t.quarterFrame else t)
                   a.tri.tick),
               noise := (fun z => if a.fc.tick.2 &&& evHalf != 0 then z.halfFrame else z)
                 ((fun z => if a.fc.tick.2 &&& evQuarter != 0 then z.quarterFrame else z)
                   (if a.odd then a.noise.tick else a.noise)),
               dmc := a.dmc.tick, odd := !a.odd } := by
  have hm : (a.haltMask ||| a.loadMask != 0) = false := by rw [hh, hl]; decide
  unfold Apu.tick
  generalize a.fc.tick = r
  obtain ⟨fc, ev⟩ := r
  dsimp only
  rw [hm]
  rfl

/-- With no length write pending, the APU tick advances the frame counter and clocks the
envelopes on quarter-frame events and the length counters on half-frame events. -/
theorem fcBus_units_clocked : ∀ a : Apu, a.haltMask = 0 → a.loadMask = 0 →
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
      (if a.fc.tick.2 &&& evHalf != 0 then a.noise.len.halfFrame else a.noise.len) := by
  intro a hh hl
  rw [fcBus_tick_eq a hh hl]
  dsimp only
  generalize (a.fc.tick.2 &&& evQuarter != 0) = q
  generalize (a.fc.tick.2 &&& evHalf != 0) = h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    cases q <;> cases h <;> cases a.odd <;> rfl

end Nes.Apu.Proofs

namespace Nes.System.Proofs.FrameCounterBus
open Nes.System

/-- A console read of `$4015` leaves the frame interrupt flag clear; a console write to `$4017`
is the frame counter's `write4017` with the inverted clock parity. -/
theorem fcBus_console_registers :
    (∀ n : Nes, (n.cpuRead 0x4015).1.apu.fc.irq = false) ∧
    (∀ (n : Nes) (v : UInt8),
      (n.cpuWrite 0x4017 v).apu.fc = n.apu.fc.write4017 v (!n.clkOdd)) := by
  refine ⟨fun n => ?_, fun n v => ?_⟩
  · unfold Nes.cpuRead
    simp only [show ¬ ((0x4015 : UInt16) < 0x2000) by decide,
      show ¬ ((0x4015 : UInt16) < 0x4000) by decide, show ((0x4015 : UInt16) < 0x4018) by decide,
      show ((0x4015 : UInt16) == 0x4016) = false by decide,
      show ((0x4015 : UInt16) == 0x4017) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold Nes.cpuWrite
    simp only [show ¬ ((0x4017 : UInt16) < 0x2000) by decide,
      show ¬ ((0x4017 : UInt16) < 0x4000) by decide, show ((0x4017 : UInt16) < 0x4018) by decide,
      show ((0x4017 : UInt16) == 0x4014) = false by decide,
      show ((0x4017 : UInt16) == 0x4016) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem fcBus_ppuDots (k : Nat) (n : Nes) :
    (Nes.ppuDots k n).apu = n.apu ∧ (Nes.ppuDots k n).cpu = n.cpu ∧
      (Nes.ppuDots k n).dma = n.dma ∧ (Nes.ppuDots k n).dmcBusy = n.dmcBusy := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih n.ppuDot
    exact ⟨h1, h2, h3, h4⟩

private theorem fcBus_latchReset (n : Nes) :
    n.latchReset.cpu.busOp = n.cpu.busOp ∧ n.latchReset.dma = n.dma ∧
      n.latchReset.dmcBusy = n.dmcBusy := by
  unfold Nes.latchReset; split <;> exact ⟨rfl, rfl, rfl⟩

/-- In a console clock step whose processor cycle reads `$4015`, with no sprite-memory copy and
no sample fetch in progress, the frame interrupt flag is clear at the end of the step, whatever
the step's own frame-counter tick did to it. -/
theorem fcBus_read_clears_in_step :
    ∀ n : Nes, n.dma.active = false → n.dmcBusy = false → n.cpu.busOp = .read 0x4015 →
      (Nes.stepCycle n).apu.fc.irq = false := by
  intro n hdma hdmc hb
  obtain ⟨l1, l2, l3⟩ := fcBus_latchReset n
  obtain ⟨-, p2, p3, p4⟩ := fcBus_ppuDots preDots n.latchReset
  unfold Nes.stepCycle
  generalize Nes.ppuDots preDots n.latchReset = m at p2 p3 p4
  dsimp only
  rw [p4, l3, hdmc, p3, l2, hdma]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hb' : m.apuTick.cpu.busOp = .read 0x4015 := by
    show m.cpu.busOp = _; rw [p2, l1, hb]
  rw [hb']
  dsimp only
  generalize hr : m.apuTick.cpuRead 0x4015 = r
  obtain ⟨r1, r2⟩ := r
  have hi : r1.apu.fc.irq = false := by
    have := fcBus_console_registers.1 m.apuTick; rw [hr] at this; exact this
  dsimp only
  obtain ⟨q1, -, -, -⟩ := fcBus_ppuDots (3 - preDots) { r1 with bus := r1.bus.latch r2 }
  show (Nes.ppuDots (3 - preDots) { r1 with bus := r1.bus.latch r2 }).apu.fc.irq = false
  rw [q1]; exact hi

end Nes.System.Proofs.FrameCounterBus
