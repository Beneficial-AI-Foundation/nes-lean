import CODE.Nes.Apu.Dmc

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Apu.Dmc`. -/

namespace Nes.Apu.Proofs
open Nes.Apu Nes.Apu.Dmc
/-- `n` fetches each delivering byte `b`. -/
def fetchN (b : UInt8) : Nat → Dmc → Dmc
  | 0, d => d
  | n + 1, d => fetchN b n (dmaComplete d b)
end Nes.Apu.Proofs
