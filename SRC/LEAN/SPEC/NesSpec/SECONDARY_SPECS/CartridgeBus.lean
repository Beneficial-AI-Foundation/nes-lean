import CODE.Nes

/-!
# Console bus: the cartridge's address space (helper specs)

Helper specs: each is used by the proof of another spec (SRC/LEAN/SPEC/DEPENDENCIES.md).

Each statement is written in the namespace, and with the `open`s, of the theorem that proves
it, so every name in it means exactly what it means there; the spec itself is `NesSpec.<name>`.
-/

namespace Nes.System.Proofs
open Nes.System
/--SECONDARY SPEC
The console bus sends cartridge-space reads to the cartridge. A processor read at any address
from $4018 to $FFFF leaves the console unchanged and returns what the cartridge answers for
that address, given the current open-bus value. A picture-chip memory read whose address,
reduced to its low 14 bits, is below $2000 returns what the cartridge's graphics memory holds
at that reduced address.
-/
def _root_.NesSpec.cart_bus : Prop :=
  (∀ (n : Nes) (a : UInt16), 0x4018 ≤ a → n.cpuRead a = (n, n.cart.cpuRead a n.bus.last)) ∧
  (∀ (cart : Nes.Cart.Cart) (ciram : ByteArray) (h : ciram.size = 2048) (a : UInt16),
    (a &&& 0x3FFF) < 0x2000 → Nes.ppuPeek cart ciram h a = cart.ppuRead (a &&& 0x3FFF))
end Nes.System.Proofs
