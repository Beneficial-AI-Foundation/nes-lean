import CODE.Nes.Ppu.Sprites

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Ppu.Sprites`. -/

namespace Nes.Ppu.Proofs.SpriteEval
open Nes.Ppu Nes.Ppu.Sprites
/-- `evalFrom d k s` runs evaluation dots `d + 1, …, d + k` (each `evalDot` on the state with
`dot` set to that dot, as `Nes.Ppu.Step` does after `advance`). -/
def evalFrom : Nat → Nat → State → State
  | _, 0, s => s
  | d, k + 1, s => evalFrom (d + 1) k (evalDot { s with dot := (d + 1).toUInt16 })
end Nes.Ppu.Proofs.SpriteEval

namespace Nes.Ppu.Proofs.SpriteEval
open Nes.Ppu Nes.Ppu.Sprites
/-- The whole of evaluation (dots 1–256) as `Nes.Ppu.Step` runs it on a visible line: each dot
sets `dot` and calls `evalDot`. -/
def evalLine (s : State) : State :=
  (List.range 256).foldl (fun t i => evalDot { t with dot := (i + 1).toUInt16 }) s
end Nes.Ppu.Proofs.SpriteEval
