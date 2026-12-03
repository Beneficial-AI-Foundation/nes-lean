import CODE.Nes.Input.Controller

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Input.Controller`. -/

namespace Nes.Input.Proofs
open Nes.Input
/-- The live buttons of a port. -/
def liveOf (s : State) : Port → Buttons
  | .p1 => s.live1
  | .p2 => s.live2
end Nes.Input.Proofs

namespace Nes.Input.Proofs
open Nes.Input
/-- The state after the game's latch sequence: set buttons, write 1, write 0. -/
def latched (s : State) (b1 b2 : Buttons) : State :=
  ((s.setButtons b1 b2).write4016 1).write4016 0
end Nes.Input.Proofs
