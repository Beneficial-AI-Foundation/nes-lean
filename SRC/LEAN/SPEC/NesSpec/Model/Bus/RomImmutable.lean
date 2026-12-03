import CODE.Nes.Cart.Mapper

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Bus.RomImmutable`. -/

namespace Nes.Cart
/-- A state-changing cartridge bus operation (reads do not change a `Cart`). -/
inductive BusOp where
  | cpuWrite (a : UInt16) (v : UInt8) (cyc : UInt64 := 0)
  | ppuWrite (a : UInt16) (v : UInt8)
  | ppuA12 (b : Bool)
end Nes.Cart

namespace Nes.Cart
namespace Cart
/-- Apply one bus operation. -/
def step (c : Cart) : BusOp → Cart
  | .cpuWrite a v cyc => c.cpuWrite a v cyc
  | .ppuWrite a v => c.ppuWrite a v
  | .ppuA12 b => c.ppuA12 b
end Cart
end Nes.Cart

namespace Nes.Cart
namespace Cart
/-- Apply a sequence of bus operations, left to right. -/
def run (c : Cart) (ops : List BusOp) : Cart := ops.foldl step c
end Cart
end Nes.Cart

namespace Nes.Cart
namespace Cart
/-- The mapper constructor (which board the cartridge is). -/
def _root_.Nes.Cart.MapperState.kind : MapperState → Nat
  | .nrom _ => 0
  | .cnrom _ => 3
  | .mmc1 _ => 1
  | .uxrom _ => 2
  | .axrom _ => 7
  | .mmc3 _ => 4
end Cart
end Nes.Cart
