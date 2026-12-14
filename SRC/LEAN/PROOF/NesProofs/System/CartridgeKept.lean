import CODE.Nes
import PROOF.NesProofs.Bus.RomImmutable
import PROOF.NesProofs.System.Clock

/-!
# The console keeps its cartridge

Every console operation that touches the cartridge does so through `Cart.cpuWrite`,
`Cart.ppuWrite` or `Cart.ppuA12`, and each of these keeps the read-only game data (`rom`) and
the mapper constructor (`st.mapper.kind`). So one clock step (`stepCycle`), any number of steps
(`runCycles`), and a frame (`runFrame`, `runFrameAudio`) keep both; a warm reset and a change of
the controller buttons do not touch the cartridge at all.

`cartKept_key c` bundles the two kept values; every lemma below says an operation keeps it.
-/

namespace Nes.System.Proofs.CartridgeKept

open Nes.System Nes.Cart

/-- The two values the console never changes: the read-only data and the mapper kind. -/
def cartKept_key (c : Cart) : Rom × Nat := (c.rom, c.st.mapper.kind)

private theorem cartKept_cpuWrite (c : Cart) (a : UInt16) (v : UInt8) (cyc : UInt64) :
    cartKept_key (c.cpuWrite a v cyc) = cartKept_key c := by
  unfold cartKept_key
  rw [Cart.cpuWrite_rom c a v cyc, ← Cart.step_kind c (.cpuWrite a v cyc)]
  rfl

private theorem cartKept_ppuWrite (c : Cart) (a : UInt16) (v : UInt8) :
    cartKept_key (c.ppuWrite a v) = cartKept_key c := by
  unfold cartKept_key
  rw [Cart.ppuWrite_rom, ← Cart.step_kind c (.ppuWrite a v)]
  rfl

private theorem cartKept_ppuA12 (c : Cart) (b : Bool) :
    cartKept_key (c.ppuA12 b) = cartKept_key c := by
  unfold cartKept_key
  rw [Cart.ppuA12_rom, ← Cart.step_kind c (.ppuA12 b)]
  rfl

private theorem cartKept_ppuDot (n : Nes) :
    cartKept_key n.ppuDot.cart = cartKept_key n.cart :=
  cartKept_ppuA12 _ _

private theorem cartKept_ppuDots (k : Nat) (n : Nes) :
    cartKept_key (Nes.ppuDots k n).cart = cartKept_key n.cart := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [Nes.ppuDots]; rw [ih, cartKept_ppuDot]

private theorem cartKept_cpuRead (n : Nes) (a : UInt16) : (n.cpuRead a).1.cart = n.cart := by
  unfold Nes.cpuRead
  repeat (first | split | rfl)

private theorem cartKept_ppuPoke (n : Nes) (a : UInt16) (v : UInt8) :
    cartKept_key (n.ppuPoke a v).cart = cartKept_key n.cart := by
  unfold Nes.ppuPoke
  dsimp only
  split
  · exact cartKept_ppuWrite _ _ _
  · split <;> rfl

private theorem cartKept_cpuWrite_nes (n : Nes) (a : UInt16) (v : UInt8) :
    cartKept_key (n.cpuWrite a v).cart = cartKept_key n.cart := by
  unfold Nes.cpuWrite
  split
  · rfl
  split
  · dsimp only
    split
    · exact cartKept_ppuPoke _ _ _
    · rfl
  split
  · repeat (first | split | rfl)
  · exact cartKept_cpuWrite _ _ _ _

/-- A cycle that reads through `cpuRead`, then runs PPU dots (and completes the CPU), keeps
the key. -/
local macro "cartKept_read" : tactic =>
  `(tactic| ((try dsimp only); rw [cartKept_ppuDots]; (try dsimp only); rw [cartKept_cpuRead]))

private theorem cartKept_dmaCycle (n : Nes) :
    cartKept_key n.dmaCycle.cart = cartKept_key n.cart := by
  unfold Nes.dmaCycle
  split
  · exact cartKept_ppuDots _ _
  · cartKept_read
  · dsimp only
    rw [cartKept_ppuDots]
    exact cartKept_cpuWrite_nes _ _ _

private theorem cartKept_stallRead (n : Nes) (first : Bool) :
    cartKept_key (n.stallRead first).cart = cartKept_key n.cart := by
  unfold Nes.stallRead
  split
  · split
    · exact cartKept_ppuDots _ _
    · cartKept_read
  · exact cartKept_ppuDots _ _

private theorem cartKept_cpuCycle (n : Nes) :
    cartKept_key n.cpuCycle.cart = cartKept_key n.cart := by
  unfold Nes.cpuCycle
  split
  · cartKept_read
  · dsimp only
    rw [cartKept_ppuDots]
    exact cartKept_cpuWrite_nes _ _ _

private theorem cartKept_dmcCycle (n : Nes) :
    cartKept_key n.dmcCycle.cart = cartKept_key n.cart := by
  unfold Nes.dmcCycle
  dsimp only
  split
  · cartKept_read
  split
  · split
    · exact cartKept_dmaCycle _
    · exact cartKept_stallRead _ _
  split
  · exact cartKept_ppuDots _ _
  split
  · exact cartKept_dmaCycle _
  split
  · exact cartKept_stallRead _ _
  · exact cartKept_cpuCycle _

private theorem cartKept_latchReset (n : Nes) : n.latchReset.cart = n.cart := by
  unfold Nes.latchReset; split <;> rfl

private theorem cartKept_body (n : Nes) :
    cartKept_key (body n).cart = cartKept_key n.cart := by
  unfold body
  split
  · rw [cartKept_dmcCycle]; exact cartKept_ppuDots _ _
  split
  · rw [cartKept_dmaCycle]; exact cartKept_ppuDots _ _
  · rw [cartKept_cpuCycle]; exact cartKept_ppuDots _ _

/-- One clock step keeps the key. -/
theorem cartKept_stepCycle (n : Nes) :
    cartKept_key n.stepCycle.cart = cartKept_key n.cart := by
  rw [stepCycle_eq]
  show cartKept_key (body n.latchReset).cart = _
  rw [cartKept_body, cartKept_latchReset]

theorem cartKept_runCycles (k : Nat) (n : Nes) :
    cartKept_key (Nes.runCycles k n).cart = cartKept_key n.cart := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [Nes.runCycles]; rw [ih, cartKept_stepCycle]

private theorem cartKept_runFrameGo (k : Nat) (f : UInt64) (n : Nes) :
    cartKept_key (Nes.runFrame.go k f n).cart = cartKept_key n.cart := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Nes.runFrame.go]
    split
    · exact cartKept_stepCycle n
    · rw [ih, cartKept_stepCycle]

theorem cartKept_runFrame (n : Nes) (fuel : Nat) :
    cartKept_key (n.runFrame fuel).cart = cartKept_key n.cart :=
  cartKept_runFrameGo _ _ _

private theorem cartKept_split {c d : Cart} (h : cartKept_key d = cartKept_key c) :
    d.rom = c.rom ∧ d.st.mapper.kind = c.st.mapper.kind := by
  unfold cartKept_key at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The console keeps the cartridge's read-only data and mapper kind through a clock step, any
number of steps and a frame (the sound-collecting frame runs the same machine); a warm reset
and a change of controller buttons leave the cartridge as it was. -/
theorem console_keeps_cartridge :
    ∀ (n : Nes),
      (n.stepCycle.cart.rom = n.cart.rom ∧
        n.stepCycle.cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
      (∀ k, (Nes.runCycles k n).cart.rom = n.cart.rom ∧
        (Nes.runCycles k n).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
      (∀ fuel, (n.runFrame fuel).cart.rom = n.cart.rom ∧
        (n.runFrame fuel).cart.st.mapper.kind = n.cart.st.mapper.kind) ∧
      (∀ ds fuel, (n.runFrameAudio ds fuel).1.cart = (n.runFrame fuel).cart) ∧
      n.reset.cart = n.cart ∧
      (∀ b1 b2, ({ n with pads := n.pads.setButtons b1 b2 } : Nes).cart = n.cart) := by
  intro n
  exact ⟨cartKept_split (cartKept_stepCycle n),
    fun k => cartKept_split (cartKept_runCycles k n),
    fun fuel => cartKept_split (cartKept_runFrame n fuel),
    fun ds fuel => by rw [Nes.runFrameAudio_fst],
    rfl, fun _ _ => rfl⟩

end Nes.System.Proofs.CartridgeKept
