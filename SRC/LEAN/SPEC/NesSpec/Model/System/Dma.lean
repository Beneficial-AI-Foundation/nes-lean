import SPEC.NesSpec.Model.System.Clock

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.System.Dma`. -/

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- The part of the machine a DMA cycle changes: the DMA unit, OAM and `OAMADDR`. -/
structure DmaView where
  dma : OamDma
  oam : ByteArray
  oamAddr : UInt8
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- One DMA cycle on the view; `src a` is the byte the CPU bus returns for `a`. -/
def DmaView.step (src : UInt16 → UInt8) (x : DmaView) : DmaView :=
  match x.dma.op with
  | .idle => { x with dma := x.dma.complete 0 }
  | .read a => { x with dma := x.dma.complete (src a) }
  | .write v =>
    { dma := x.dma.complete v, oam := x.oam.set! x.oamAddr.toNat v, oamAddr := x.oamAddr + 1 }
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- `k` DMA cycles. -/
def DmaView.run (src : UInt16 → UInt8) : Nat → DmaView → DmaView
  | 0, x => x
  | k + 1, x => DmaView.run src k (x.step src)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- OAM after writing `f 0, …, f (k-1)` through `$2004` from `OAMADDR = a`. -/
def oamFill (oam : ByteArray) (a : UInt8) (f : Nat → UInt8) : Nat → ByteArray
  | 0 => oam
  | k + 1 => (oamFill oam a f k).set! (a + k.toUInt8).toNat (f k)
end Nes.System.Proofs

namespace Nes.System.Proofs
open Nes.System Nes.Ppu Nes.Bus
/-- The DMC DMA unit is idle and stays so: no fetch under way, no OAM realignment pending, and
no sample playing (`bytesRemaining = 0`, so the DMC never requests a fetch). -/
structure DmcIdle (n : Nes) : Prop where
  left : n.dmcLeft = 0
  align : n.dmcAlign = false
  bytes : n.apu.dmc.bytesRemaining = 0
end Nes.System.Proofs
