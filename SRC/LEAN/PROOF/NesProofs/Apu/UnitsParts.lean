import CODE.Nes.Apu.Apu

/-!
# `Nes.Apu.Proofs.UnitsParts` — the tone and noise units on their clocks, registers and channels

## Spec

* `length_load`: a length-counter load with the channel enabled takes `lengthLoad (v >>> 3)`
  (the table entry at bits 7–3 of the written byte).
* `envelope_clock`: a quarter-frame clock with the start flag set puts the decay level at 15;
  without it and with the divider at 0, the decay level takes one `nextDecay` step.
* `sweep_silences`: a pulse channel whose sweep unit mutes it (with its own negate mode)
  outputs 0.
* `channel_negate_mode`: pulse 1 powers on in ones' complement mode and pulse 2 in two's
  complement, and an APU tick, register write or reset changes neither channel's mode.
* `noise_uses_mode`: when the noise timer is 0, a tick steps the LFSR with the channel's own
  mode bit.
* `sweep_up`: without negate, the sweep target is the period plus the shifted period.

(`length_dec` is in `PROOF.NesProofs.Apu.Units`.)

Method: definitional unfolding and `simp`.
-/

namespace Nes.Apu.Proofs

open Nes.Apu

theorem length_load (l : Length) (v : UInt8) :
    (l.load true v).counter = lengthLoad (v >>> 3) := rfl

theorem envelope_clock :
    (∀ e : Envelope, e.start = true → e.quarterFrame.decay = 15) ∧
    (∀ e : Envelope, e.start = false → e.divider = 0 →
      e.quarterFrame.decay = Envelope.nextDecay e.decay e.loop) := by
  refine ⟨fun e h => ?_, fun e hs hd => ?_⟩
  · simp [Envelope.quarterFrame, h]
  · simp [Envelope.quarterFrame, hs, hd]

theorem sweep_silences (p : Pulse) (h : p.sweep.muted p.ones p.period = true) :
    p.output = 0 := by
  simp [Pulse.output, h]

theorem noise_uses_mode (n : Noise) (h : n.timer = 0) :
    n.tick.lfsr = lfsrStep n.mode n.lfsr := by
  simp [Noise.tick, h]

theorem sweep_up (s : Sweep) (ones : Bool) (p : UInt16) (h : s.negate = false) :
    s.target ones p = p + (p >>> s.shift.toUInt16) := by
  simp [Sweep.target, h]

private theorem unitsParts_tick_ones (a : Apu) :
    a.tick.p1.ones = a.p1.ones ∧ a.tick.p2.ones = a.p2.ones := by
  unfold Apu.tick
  generalize a.fc.tick = r
  obtain ⟨fc, ev⟩ := r
  dsimp only
  generalize a.odd = s
  generalize (ev &&& evQuarter != 0) = q
  generalize (ev &&& evHalf != 0) = h
  generalize (a.haltMask ||| a.loadMask != 0) = m
  cases s <;> cases q <;> cases h <;> cases m <;> exact ⟨rfl, rfl⟩

private theorem unitsParts_pulse_write_ones (p : Pulse) (r v : UInt8) :
    (p.write r v).ones = p.ones := by
  unfold Pulse.write; split <;> rfl

private theorem unitsParts_setLen_pulses (a : Apu) (b : UInt8) (k : UInt32) (old new : Length) :
    (a.setLen b k old new).1.p1 = a.p1 ∧ (a.setLen b k old new).1.p2 = a.p2 := by
  unfold Apu.setLen; split <;> exact ⟨rfl, rfl⟩

private theorem unitsParts_write_ones (a : Apu) (addr : UInt16) (v : UInt8) (odd : Bool) :
    (a.write addr v odd).p1.ones = a.p1.ones ∧ (a.write addr v odd).p2.ones = a.p2.ones := by
  unfold Apu.write
  dsimp only
  repeat' split
  all_goals simp only [unitsParts_pulse_write_ones, unitsParts_setLen_pulses, Apu.write4015,
    Pulse.setEnabled, and_self]

theorem channel_negate_mode :
    Apu.powerOn.p1.ones = true ∧ Apu.powerOn.p2.ones = false ∧
    (∀ a : Apu, a.tick.p1.ones = a.p1.ones ∧ a.tick.p2.ones = a.p2.ones) ∧
    (∀ (a : Apu) (addr : UInt16) (v : UInt8) (odd : Bool),
      (a.write addr v odd).p1.ones = a.p1.ones ∧ (a.write addr v odd).p2.ones = a.p2.ones) ∧
    (∀ a : Apu, a.reset.p1.ones = a.p1.ones ∧ a.reset.p2.ones = a.p2.ones) := by
  exact ⟨rfl, rfl, unitsParts_tick_ones, unitsParts_write_ones, fun _ => ⟨rfl, rfl⟩⟩

end Nes.Apu.Proofs
