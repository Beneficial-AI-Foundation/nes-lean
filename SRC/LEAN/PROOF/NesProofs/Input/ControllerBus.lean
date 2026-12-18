import PROOF.NesProofs.System.Clock
import PROOF.NesProofs.System.Interrupts
import SPEC.NesSpec.Model.System.Interrupts

/-!
# `Nes.System.Proofs.ControllerBus` — the controllers on the console bus

* `controllers_bus`: a console read of `$4016` (`$4017`) is the controller read of port 1
  (port 2), with that read's bit in D0; a console write to `$4016` is `write4016`.
* `controllers_step`, `controllers_step_write`: the same inside one console clock step
  (`Nes.stepCycle`), with no sprite-memory copy and no sample fetch in progress: the cycle's
  controller state and the D0 bit of the cycle's bus byte (`cycleData`).
* `controller_writes_idle`, `controller_writes_release`: a `$4016` write with bit 0 clear
  changes nothing while the latch is released, and releases a held latch by loading both
  shift registers from the live buttons.
-/

namespace Nes.System.Proofs.ControllerBus

open Nes.System Nes.Input

/-- D0 of a partially driven read whose driven value is one bit. -/
private theorem controllerBus_mergeOpen (x b : UInt8) :
    Nes.Bus.mergeOpen Input.drivenMask (x &&& 1) b &&& 1 = x &&& 1 := by
  apply UInt8.toBitVec_inj.mp
  unfold Nes.Bus.mergeOpen Input.drivenMask
  ext i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_not, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not]
  generalize (UInt8.toBitVec 1)[i] = c
  cases c <;> simp

/-- A controller read returns one bit. -/
private theorem controllerBus_read_bit (s : State) (port : Port) :
    (s.read port).2 &&& 1 = (s.read port).2 := by
  have h : ∀ x : UInt8, x &&& 1 &&& 1 = x &&& 1 := by
    intro x; rw [UInt8.and_assoc]; rfl
  unfold State.read
  cases port <;> cases s.strobe <;> simp only [Bool.false_eq_true, ↓reduceIte, Pad.read, h]

private theorem controllerBus_read_eq (s : State) (port : Port) :
    ∃ x, (s.read port).2 = x &&& 1 := ⟨(s.read port).2, (controllerBus_read_bit s port).symm⟩

/-- A console read of `$4016` is a read of controller port 1 and of `$4017` a read of port 2:
only the controller state changes, and D0 of the byte read is the controller's bit; a console
write to `$4016` is the controller write. -/
theorem controllers_bus :
    ∀ (n : Nes),
      ((n.cpuRead 0x4016).1 = { n with pads := (n.pads.read .p1).1 } ∧
        (n.cpuRead 0x4016).2 &&& 1 = (n.pads.read .p1).2) ∧
      ((n.cpuRead 0x4017).1 = { n with pads := (n.pads.read .p2).1 } ∧
        (n.cpuRead 0x4017).2 &&& 1 = (n.pads.read .p2).2) ∧
      (∀ v, n.cpuWrite 0x4016 v = { n with pads := n.pads.write4016 v }) := by
  intro n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold Nes.cpuRead; simp
  · unfold Nes.cpuRead
    simp only [show ¬ ((0x4016 : UInt16) < 0x2000) by decide,
      show ¬ ((0x4016 : UInt16) < 0x4000) by decide, show ((0x4016 : UInt16) < 0x4018) by decide,
      ↓reduceIte, beq_self_eq_true]
    obtain ⟨x, hx⟩ := controllerBus_read_eq n.pads .p1
    rw [hx]; exact controllerBus_mergeOpen x _
  · unfold Nes.cpuRead; simp
  · unfold Nes.cpuRead
    simp only [show ¬ ((0x4017 : UInt16) < 0x2000) by decide,
      show ¬ ((0x4017 : UInt16) < 0x4000) by decide, show ((0x4017 : UInt16) < 0x4018) by decide,
      ↓reduceIte, beq_self_eq_true, show ((0x4017 : UInt16) == 0x4016) = false by decide,
      Bool.false_eq_true]
    obtain ⟨x, hx⟩ := controllerBus_read_eq n.pads .p2
    rw [hx]; exact controllerBus_mergeOpen x _
  · intro v; unfold Nes.cpuWrite; simp

/-- The machine at the start of the cycle's bus access has the controllers and the bus
operation of the machine the cycle started from. -/
private theorem controllerBus_pre (n : Nes) :
    (Nes.ppuDots preDots n.latchReset).apuTick.pads = n.pads ∧
      (Nes.ppuDots preDots n.latchReset).apuTick.cpu.busOp = n.cpu.busOp := by
  unfold Nes.latchReset; split <;> exact ⟨rfl, rfl⟩

/-- With no copy and no sample fetch, the cycle is the processor's cycle. -/
private theorem controllerBus_step_eq (n : Nes) (hdma : n.dma.active = false)
    (hdmc : n.dmcBusy = false) :
    (Nes.stepCycle n).pads = (Nes.ppuDots preDots n.latchReset).apuTick.cpuCycle.pads := by
  have h2 : (Nes.ppuDots preDots n.latchReset).dma.active = false := by rw [pre_dma]; exact hdma
  have h3 : (Nes.ppuDots preDots n.latchReset).dmcBusy = false := by
    rw [pre_dmcBusy]; exact hdmc
  rw [stepCycle_eq]
  show (body n.latchReset).pads = _
  unfold body
  simp only [h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem controllerBus_read_step (n : Nes) (a : UInt16) (hdma : n.dma.active = false)
    (hdmc : n.dmcBusy = false) (hb : n.cpu.busOp = .read a) :
    (Nes.stepCycle n).pads =
        ((Nes.ppuDots preDots n.latchReset).apuTick.cpuRead a).1.pads ∧
      cycleData n = ((Nes.ppuDots preDots n.latchReset).apuTick.cpuRead a).2 := by
  rw [controllerBus_step_eq n hdma hdmc]
  unfold cycleData cpuPre busAccess Nes.cpuCycle
  obtain ⟨-, hb'⟩ := controllerBus_pre n
  generalize (Nes.ppuDots preDots n.latchReset).apuTick = m at hb' ⊢
  rw [hb'] at *
  rw [hb]
  exact ⟨rfl, rfl⟩

/-- In a console clock step whose processor cycle reads `$4016` (`$4017`), with no
sprite-memory copy and no sample fetch in progress, the controllers advance as one read of
port 1 (port 2), and D0 of the byte the processor receives is that read's bit. -/
theorem controllers_step :
    ∀ (n : Nes) (port : Port), n.dma.active = false → n.dmcBusy = false →
      n.cpu.busOp = .read (match port with | .p1 => 0x4016 | .p2 => 0x4017) →
      (Nes.stepCycle n).pads = (n.pads.read port).1 ∧
        (cycleData n) &&& 1 = (n.pads.read port).2 := by
  intro n port hdma hdmc hb
  obtain ⟨hp, -⟩ := controllerBus_pre n
  cases port
  · obtain ⟨e1, e2⟩ := controllerBus_read_step n _ hdma hdmc hb
    rw [e1, e2]
    generalize (Nes.ppuDots preDots n.latchReset).apuTick = m at hp ⊢
    obtain ⟨⟨r1, r2⟩, -, -⟩ := controllers_bus m
    rw [r1, r2, hp]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := controllerBus_read_step n _ hdma hdmc hb
    rw [e1, e2]
    generalize (Nes.ppuDots preDots n.latchReset).apuTick = m at hp ⊢
    obtain ⟨-, ⟨r1, r2⟩, -⟩ := controllers_bus m
    rw [r1, r2, hp]
    exact ⟨rfl, rfl⟩

/-- In a console clock step whose processor cycle writes `v` to `$4016`, with no
sprite-memory copy and no sample fetch in progress, the controllers take the write. -/
theorem controllers_step_write :
    ∀ (n : Nes) (v : UInt8), n.dma.active = false → n.dmcBusy = false →
      n.cpu.busOp = .write 0x4016 v → (Nes.stepCycle n).pads = n.pads.write4016 v := by
  intro n v hdma hdmc hb
  rw [controllerBus_step_eq n hdma hdmc]
  unfold Nes.cpuCycle
  obtain ⟨hp, hb'⟩ := controllerBus_pre n
  generalize (Nes.ppuDots preDots n.latchReset).apuTick = m at hp hb' ⊢
  rw [hb', hb]
  dsimp only
  show (m.cpuWrite 0x4016 v).pads = _
  rw [(controllers_bus m).2.2 v, hp]

/-- A `$4016` write with bit 0 clear while the latch is released changes nothing. -/
theorem controller_writes_idle :
    ∀ (s : State) (v : UInt8), s.strobe = false → v &&& 1 = 0 → s.write4016 v = s := by
  intro s v hs hv
  simp [State.write4016, hs, hv]

/-- A `$4016` write with bit 0 clear while the latch is held releases it and loads both
shift registers from the live buttons. -/
theorem controller_writes_release :
    ∀ (s : State) (v : UInt8), s.strobe = true → v &&& 1 = 0 →
      s.write4016 v =
        { s with strobe := false, p1 := { shift := s.live1 }, p2 := { shift := s.live2 } } := by
  intro s v hs hv
  simp [State.write4016, hs, hv]

end Nes.System.Proofs.ControllerBus
