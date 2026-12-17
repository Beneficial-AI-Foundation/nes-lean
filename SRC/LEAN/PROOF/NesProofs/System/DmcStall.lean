import PROOF.NesProofs.System.Clock
import PROOF.NesProofs.System.Dma

/-! # The sample channel's fetch pause on the console

`Apu.Dmc.dmaStall` is the table of pause lengths. This file follows what the console
(`Nes.stepCycle`) does with a sample-fetch request when no sprite-memory copy runs and the
RESET line is released: on a processor read cycle it starts a pause of `dmaStall (!clkOdd) false
false` cycles (3 from a get cycle, 4 from a put cycle) during which the CPU core is not clocked,
and after which the fetched byte is in the sample buffer and the DMC DMA unit is idle; on a
processor write cycle no pause starts. It also states when the DMC DMA unit is busy and in
which order the sample bytes are read.
-/

namespace Nes.System.Proofs.DmcStall

open Nes.System Nes.System.Proofs

/-- The fields a cycle of the DMC DMA pause keeps (or, for the clock parity, that only the clock
tick changes). -/
structure Kept (n m : Nes) : Prop where
  cpu : m.cpu = n.cpu
  left : m.dmcLeft = n.dmcLeft
  align : m.dmcAlign = n.dmcAlign
  dma : m.dma = n.dma
  rst : m.resetLine = n.resetLine
  odd : m.clkOdd = n.clkOdd

theorem Kept.refl (n : Nes) : Kept n n := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Nes} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
    h2.6.trans h1.6⟩

theorem kept_ppuDot (n : Nes) : Kept n n.ppuDot := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ppuDot_apu (n : Nes) : n.ppuDot.apu = n.apu := rfl

theorem kept_cpuRead (n : Nes) (a : UInt16) : Kept n (n.cpuRead a).1 := by
  unfold Nes.cpuRead
  split
  · exact .refl _
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ppuPoke_left (n : Nes) (a : UInt16) (v : UInt8) : (n.ppuPoke a v).dmcLeft = n.dmcLeft := by
  unfold Nes.ppuPoke; dsimp only
  repeat' split
  all_goals rfl

theorem cpuWrite_left (n : Nes) (a : UInt16) (v : UInt8) : (n.cpuWrite a v).dmcLeft = n.dmcLeft := by
  unfold Nes.cpuWrite
  split
  · rfl
  split
  · generalize n.ppu.cpuWrite a v = r
    obtain ⟨ppu, wr⟩ := r
    dsimp only
    cases wr with
    | none => rfl
    | some w => exact ppuPoke_left _ _ _
  repeat' split
  all_goals rfl

theorem kept_stallRead (n : Nes) (first : Bool) : Kept n (n.stallRead first) := by
  unfold Nes.stallRead
  split
  · rename_i a _
    split
    · exact kept_ppuDot n
    · have h := kept_cpuRead n a
      generalize n.cpuRead a = r at h
      obtain ⟨m, v⟩ := r
      exact h.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact kept_ppuDot n

/-- A cycle in which the DMC DMA unit is busy (RESET released): the dots, the APU tick, the
DMC DMA cycle, the clock tick. -/
theorem step_busy (n : Nes) (hr : n.resetLine = false) (hb : n.dmcBusy = true) :
    Nes.stepCycle n = n.ppuDot.ppuDot.apuTick.dmcCycle.tick := by
  have hb2 : (Nes.ppuDots preDots n).dmcBusy = true := hb
  rw [stepCycle_eq, latchReset_of n hr]
  unfold body
  simp only [hb2, ite_true]
  rfl

/-- The fields the pause follows, with the count of cycles left. -/
structure Pause (n : Nes) (k : UInt8) : Prop where
  rst : n.resetLine = false
  dma : n.dma.active = false
  align : n.dmcAlign = false
  left : n.dmcLeft = k

/-- The halt cycle: a pending request on a processor read cycle starts the count. -/
theorem step_halt (n : Nes) (a : UInt16) (hr : n.resetLine = false) (hd : n.dma.active = false)
    (ha : n.dmcAlign = false) (h0 : n.dmcLeft = 0) (hreq : n.apu.dmc.dmaRequest = true)
    (hop : n.cpu.busOp = .read a) :
    Pause (Nes.stepCycle n) (Apu.Dmc.dmaStall (!n.clkOdd) false false - 1) ∧
      (Nes.stepCycle n).cpu = n.cpu ∧ (Nes.stepCycle n).clkOdd = !n.clkOdd := by
  have hb : n.dmcBusy = true := by
    unfold Nes.dmcBusy; rw [hreq]; simp
  rw [step_busy n hr hb]
  have hk : Kept n n.ppuDot.ppuDot.apuTick := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize n.ppuDot.ppuDot.apuTick = p at hk
  have hp : p.dmcCycle =
      { p with dmcLeft := Apu.Dmc.dmaStall (!p.clkOdd) false false - 1 }.stallRead true := by
    unfold Nes.dmcCycle
    simp only [hk.left, h0, hk.align, ha, hk.dma, hd, hk.cpu, hop]
    rfl
  rw [hp]
  have h := kept_stallRead { p with dmcLeft := Apu.Dmc.dmaStall (!p.clkOdd) false false - 1 } true
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (Nes.stallRead _ true).resetLine = _; rw [h.rst]; exact hk.rst.trans hr
  · show (Nes.stallRead _ true).dma.active = _; rw [h.dma]; show p.dma.active = _
    rw [hk.dma]; exact hd
  · show (Nes.stallRead _ true).dmcAlign = _; rw [h.align]; exact hk.align.trans ha
  · show (Nes.stallRead _ true).dmcLeft = _; rw [h.left]; show _ - 1 = _; rw [hk.odd]
  · show (Nes.stallRead _ true).cpu = _; rw [h.cpu]; exact hk.cpu
  · show (!(Nes.stallRead _ true).clkOdd) = _; rw [h.odd]; show (!p.clkOdd) = _; rw [hk.odd]

/-- A halt / dummy / alignment cycle of the pause: the count goes down by one. -/
theorem step_mid (n : Nes) (k : UInt8) (hs : Pause n k) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    Pause (Nes.stepCycle n) (k - 1) ∧ (Nes.stepCycle n).cpu = n.cpu := by
  have hb : n.dmcBusy = true := by
    unfold Nes.dmcBusy; rw [hs.left]; simp [hk0]
  rw [step_busy n hs.rst hb]
  have hk : Kept n n.ppuDot.ppuDot.apuTick := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize n.ppuDot.ppuDot.apuTick = p at hk
  have hp : p.dmcCycle = { p with dmcLeft := k - 1 }.stallRead false := by
    unfold Nes.dmcCycle
    simp only [hk.left, hs.left, hk.dma, hs.dma, hk1, hk0, beq_iff_eq, bne_iff_ne, ne_eq,
      not_false_eq_true, ite_true, ite_false, Bool.false_eq_true]
  rw [hp]
  have h := kept_stallRead { p with dmcLeft := k - 1 } false
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (Nes.stallRead _ false).resetLine = _; rw [h.rst]; exact hk.rst.trans hs.rst
  · show (Nes.stallRead _ false).dma.active = _; rw [h.dma]; show p.dma.active = _
    rw [hk.dma]; exact hs.dma
  · show (Nes.stallRead _ false).dmcAlign = _; rw [h.align]; exact hk.align.trans hs.align
  · show (Nes.stallRead _ false).dmcLeft = _; rw [h.left]
  · show (Nes.stallRead _ false).cpu = _; rw [h.cpu]; exact hk.cpu

theorem dmaComplete_full (d : Apu.Dmc) (b : UInt8) :
    (d.dmaComplete b).buffer = b ∧ (d.dmaComplete b).bufferEmpty = false := by
  unfold Apu.Dmc.dmaComplete; split <;> exact ⟨rfl, rfl⟩

/-- The fetch cycle: the byte goes into the sample buffer and the DMC DMA unit is idle. -/
theorem step_fetch (n : Nes) (hs : Pause n 1) :
    Pause (Nes.stepCycle n) 0 ∧ (Nes.stepCycle n).cpu = n.cpu ∧
      (Nes.stepCycle n).apu.dmc.bufferEmpty = false := by
  have hb : n.dmcBusy = true := by
    unfold Nes.dmcBusy; rw [hs.left]; simp
  rw [step_busy n hs.rst hb]
  have hk : Kept n n.ppuDot.ppuDot.apuTick := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize n.ppuDot.ppuDot.apuTick = p at hk
  have hl : p.dmcLeft = 1 := hk.left.trans hs.left
  have hd : p.dma.active = false := by rw [hk.dma]; exact hs.dma
  unfold Nes.dmcCycle
  simp only [hl, hd, Bool.false_and, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
  have h := kept_cpuRead p p.apu.dmc.dmaAddr
  generalize p.cpuRead p.apu.dmc.dmaAddr = r at h
  obtain ⟨m, v⟩ := r
  dsimp only at h ⊢
  have hf := dmaComplete_full m.apu.dmc v
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ?_, hf.2⟩
  · show m.resetLine = _; rw [h.rst]; exact hk.rst.trans hs.rst
  · show m.dma.active = _; rw [h.dma]; exact hd
  · show m.cpu = _; rw [h.cpu]; exact hk.cpu

theorem dmaStall_get : (Apu.Dmc.dmaStall true false false).toNat = 3 := rfl
theorem dmaStall_put : (Apu.Dmc.dmaStall false false false).toNat = 4 := rfl

/-- **The console's sample-fetch pause.** With RESET released, no sprite-memory copy running,
the DMC DMA unit idle and a fetch requested, a processor read cycle starts a pause of
`dmaStall (!clkOdd) false false` cycles (3 from a get cycle, 4 from a put cycle): the CPU core is
not clocked during it, and at its end the DMC DMA unit is idle and the sample buffer full. -/
theorem stall_console (n : Nes) (a : UInt16) (hr : n.resetLine = false)
    (hd : n.dma.active = false) (ha : n.dmcAlign = false) (h0 : n.dmcLeft = 0)
    (hreq : n.apu.dmc.dmaRequest = true) (hop : n.cpu.busOp = .read a) :
    (∀ j, j ≤ (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat → (Nes.runCycles j n).cpu = n.cpu) ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).dmcLeft = 0 ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).dmcAlign = false ∧
    (Nes.runCycles (Apu.Dmc.dmaStall (!n.clkOdd) false false).toNat n).apu.dmc.bufferEmpty =
      false := by
  have s1 := step_halt n a hr hd ha h0 hreq hop
  cases hodd : n.clkOdd with
  | false =>
    rw [hodd] at s1
    have s2 := step_mid _ _ s1.1 (by decide) (by decide)
    have s3 := step_fetch _ s2.1
    rw [show (!false) = true from rfl, dmaStall_get]
    refine ⟨fun j hj => ?_, s3.1.left, s3.1.align, s3.2.2⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => exact s1.2.1
    | 2, _ => exact s2.2.trans s1.2.1
    | 3, _ => exact s3.2.1.trans (s2.2.trans s1.2.1)
    | _ + 4, h => omega
  | true =>
    rw [hodd] at s1
    have s2 := step_mid _ _ s1.1 (by decide) (by decide)
    have s3 := step_mid _ _ s2.1 (by decide) (by decide)
    have s4 := step_fetch _ s3.1
    rw [show (!true) = false from rfl, dmaStall_put]
    refine ⟨fun j hj => ?_, s4.1.left, s4.1.align, s4.2.2⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => exact s1.2.1
    | 2, _ => exact s2.2.trans s1.2.1
    | 3, _ => exact s3.2.trans (s2.2.trans s1.2.1)
    | 4, _ => exact s4.2.1.trans (s3.2.trans (s2.2.trans s1.2.1))
    | _ + 5, h => omega

/-- **A processor write is not paused.** A fetch requested on a processor write cycle (RESET
released, no sprite-memory copy, DMC DMA unit idle) starts no pause on that cycle. -/
theorem stall_waits_on_write (n : Nes) (a : UInt16) (v : UInt8) (hr : n.resetLine = false)
    (hd : n.dma.active = false) (ha : n.dmcAlign = false) (h0 : n.dmcLeft = 0)
    (hreq : n.apu.dmc.dmaRequest = true) (hop : n.cpu.busOp = .write a v) :
    (Nes.stepCycle n).dmcLeft = 0 := by
  have hb : n.dmcBusy = true := by
    unfold Nes.dmcBusy; rw [hreq]; simp
  rw [step_busy n hr hb]
  have hk : Kept n n.ppuDot.ppuDot.apuTick := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize n.ppuDot.ppuDot.apuTick = p at hk
  have hp : p.dmcCycle = p.cpuCycle := by
    unfold Nes.dmcCycle
    simp only [hk.left, h0, hk.align, ha, hk.dma, hd, hk.cpu, hop]
    rfl
  rw [hp]
  show p.cpuCycle.dmcLeft = 0
  unfold Nes.cpuCycle
  rw [hk.cpu, hop]
  show (p.cpuWrite a v).dmcLeft = 0
  rw [cpuWrite_left, hk.left, h0]

/-- The DMC DMA stall table at the two entries the console uses outside sprite-memory copies. -/
theorem T_APU_3_stall_used :
    Apu.Dmc.dmaStall true false false = 3 ∧ Apu.Dmc.dmaStall false false false = 4 :=
  ⟨rfl, rfl⟩

/-- The sample channel requests a fetch exactly when its buffer is empty with bytes left, and the
fetch address is its current address. -/
theorem request_rule (d : Apu.Dmc) :
    d.dmaRequest = (d.bufferEmpty && d.bytesRemaining != 0) ∧ d.dmaAddr = d.curAddr :=
  ⟨rfl, rfl⟩

/-- The DMC DMA unit is busy exactly while a fetch is under way, the sprite-memory copy must
realign after one, or the sample channel wants a byte. -/
theorem dmc_halt_condition (n : Nes) :
    n.dmcBusy = true ↔
      (n.dmcLeft ≠ 0 ∨ n.dmcAlign = true ∨
        (n.apu.dmc.bufferEmpty = true ∧ n.apu.dmc.bytesRemaining ≠ 0)) := by
  unfold Nes.dmcBusy Apu.Dmc.dmaRequest
  simp [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, or_assoc]

/-- A started sample is read from `$C000 + 64·A`, each fetch moves on to the next address
(away from `$FFFF` and from a looping sample's last byte), and the fetched byte goes into the
sample buffer. -/
theorem sample_bytes_in_order :
    (∀ d : Apu.Dmc, d.bytesRemaining = 0 →
      (Apu.Dmc.setEnabled d true).curAddr = 0xC000 + d.addrReg.toUInt16 * 64) ∧
    (∀ (d : Apu.Dmc) (b : UInt8), d.bytesRemaining ≠ 0 → d.curAddr ≠ 0xFFFF →
      (d.loop = false ∨ d.bytesRemaining ≠ 1) →
      (Apu.Dmc.dmaComplete d b).curAddr = d.curAddr + 1) ∧
    (∀ (d : Apu.Dmc) (b : UInt8),
      (Apu.Dmc.dmaComplete d b).buffer = b ∧ (Apu.Dmc.dmaComplete d b).bufferEmpty = false) := by
  refine ⟨fun d h => ?_, fun d b hr ha hl => ?_, dmaComplete_full⟩
  · unfold Apu.Dmc.setEnabled; simp [h, Apu.Dmc.startAddr]
  · unfold Apu.Dmc.dmaComplete Apu.Dmc.nextAddr
    have hr' : (d.bytesRemaining == 0) = false := by simpa using hr
    have hrst : ((d.bytesRemaining - 1 == 0) && d.loop) = false := by
      rcases hl with hl | hl
      · rw [hl]; simp
      · have : d.bytesRemaining - 1 ≠ 0 := by
          intro h; apply hl
          have := congrArg (· + 1) h; simpa using this
        simp [this]
    simp only [hr', hrst, Bool.false_eq_true, ite_false]
    simp [ha]

end Nes.System.Proofs.DmcStall
