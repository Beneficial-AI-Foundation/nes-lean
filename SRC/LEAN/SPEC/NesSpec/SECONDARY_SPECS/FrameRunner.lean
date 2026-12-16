import CODE.Nes

/-!
# Frame runner (helper specs)

Helper specs: each is used, or is meant to be used, by the proof of another spec
(SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs.FrameRunner
open Nes.System
/--SECONDARY SPEC
What the emulator runs per frame (Nes.runFrame, used by `nes run`, and Nes.runFrameAudio, used by `nes run` with audio and by the C entry point nes_core_frame) is k console clock steps (Nes.runCycles k, one CPU cycle each) for some k at most the fuel, and no step before the k-th changes the frame number (the console's `frame` field, which counts the PPU's returns to scanline 0, dot 0; not the APU frame counter). Either k > 0, the k-th step changes the frame number, and the result is the state after it with the frame-ready flag cleared; or k equals the fuel, no step up to the k-th changes the frame number, and the result is the state after the k steps, with the flag left as it is. Nes.runFrameAudio leaves the console in the same state as Nes.runFrame with the same fuel.
-/
def _root_.NesSpec.runFrame_steps : Prop :=
  (∀ (n : Nes) (fuel : Nat), ∃ k, k ≤ fuel ∧
    (∀ j, 0 < j → j < k → (Nes.runCycles j n).frame = n.frame) ∧
    ((0 < k ∧ (Nes.runCycles k n).frame ≠ n.frame ∧
        n.runFrame fuel = (Nes.runCycles k n).clearFrameReady) ∨
      (k = fuel ∧ (∀ j, 0 < j → j ≤ k → (Nes.runCycles j n).frame = n.frame) ∧
        n.runFrame fuel = Nes.runCycles k n))) ∧
  (∀ (n : Nes) (ds : Nes.Frontend.Downsampler) (fuel : Nat),
    (n.runFrameAudio ds fuel).1 = n.runFrame fuel)
end Nes.System.Proofs.FrameRunner
