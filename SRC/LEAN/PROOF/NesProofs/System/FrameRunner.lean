import CODE.Nes

/-!
# `runFrame` is a run of console clock steps (shared bridge)

`Nes.runFrame fuel` (and `Nes.runFrameAudio`, whose machine is the same) is `Nes.runCycles k`
for some `k ≤ fuel`: either the `k`-th step is the first that changes `frame`, and the result
is that state with `frameReady` cleared, or no step up to `fuel` changes `frame` and the result
is `Nes.runCycles fuel` unchanged.
-/

namespace Nes.System.Proofs.FrameRunner

open Nes.System

/-- `runCycles (j + 1) n` is `runCycles j` from the state after one step. -/
private theorem frameRunner_runCycles_succ (j : Nat) (n : Nes) :
    Nes.runCycles (j + 1) n = Nes.runCycles j n.stepCycle := rfl

/-- The loop of `runFrame`, for any reference frame number `f`. -/
private theorem frameRunner_go (f : UInt64) : ∀ (fuel : Nat) (n : Nes), ∃ k, k ≤ fuel ∧
    (∀ j, 0 < j → j < k → (Nes.runCycles j n).frame = f) ∧
    ((0 < k ∧ (Nes.runCycles k n).frame ≠ f ∧
        Nes.runFrame.go fuel f n = (Nes.runCycles k n).clearFrameReady) ∨
      (k = fuel ∧ (∀ j, 0 < j → j ≤ k → (Nes.runCycles j n).frame = f) ∧
        Nes.runFrame.go fuel f n = Nes.runCycles k n))
  | 0, n => ⟨0, Nat.le_refl _, fun _ h1 h2 => absurd h2 (by omega),
      Or.inr ⟨rfl, fun _ h1 h2 => absurd h2 (by omega), rfl⟩⟩
  | fuel + 1, n => by
    by_cases hf : n.stepCycle.frame = f
    · obtain ⟨k, hk, hlt, hcase⟩ := frameRunner_go f fuel n.stepCycle
      have hgo : Nes.runFrame.go (fuel + 1) f n = Nes.runFrame.go fuel f n.stepCycle := by
        simp [Nes.runFrame.go, hf]
      have hall : ∀ j, 0 < j → j < k + 1 → (Nes.runCycles j n).frame = f := by
        intro j hj1 hj2
        cases j with
        | zero => omega
        | succ j =>
          rw [frameRunner_runCycles_succ]
          cases j with
          | zero => exact hf
          | succ j => exact hlt (j + 1) (by omega) (by omega)
      refine ⟨k + 1, by omega, hall, ?_⟩
      rcases hcase with ⟨hk0, hne, heq⟩ | ⟨hkf, hle, heq⟩
      · exact Or.inl ⟨by omega, by rw [frameRunner_runCycles_succ]; exact hne,
          by rw [hgo, heq, frameRunner_runCycles_succ]⟩
      · refine Or.inr ⟨by omega, ?_, by rw [hgo, heq, frameRunner_runCycles_succ]⟩
        intro j hj1 hj2
        cases j with
        | zero => omega
        | succ j =>
          rw [frameRunner_runCycles_succ]
          cases j with
          | zero => exact hf
          | succ j => exact hle (j + 1) (by omega) (by omega)
    · refine ⟨1, by omega, fun _ h1 h2 => absurd h2 (by omega), Or.inl ⟨by omega, hf, ?_⟩⟩
      simp [Nes.runFrame.go, hf, Nes.runCycles]

/-- Shared bridge: `runFrame` and `runFrameAudio` are `k ≤ fuel` clock steps, then
`clearFrameReady` if the last of them changed `frame`. -/
theorem runFrame_steps :
    (∀ (n : Nes) (fuel : Nat), ∃ k, k ≤ fuel ∧
      (∀ j, 0 < j → j < k → (Nes.runCycles j n).frame = n.frame) ∧
      ((0 < k ∧ (Nes.runCycles k n).frame ≠ n.frame ∧
          n.runFrame fuel = (Nes.runCycles k n).clearFrameReady) ∨
        (k = fuel ∧ (∀ j, 0 < j → j ≤ k → (Nes.runCycles j n).frame = n.frame) ∧
          n.runFrame fuel = Nes.runCycles k n))) ∧
    (∀ (n : Nes) (ds : Nes.Frontend.Downsampler) (fuel : Nat),
      (n.runFrameAudio ds fuel).1 = n.runFrame fuel) :=
  ⟨fun n fuel => frameRunner_go n.frame fuel n, Nes.runFrameAudio_fst⟩

end Nes.System.Proofs.FrameRunner
