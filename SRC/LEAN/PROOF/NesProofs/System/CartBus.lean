import CODE.Nes.System.Nes

/-!
# The console bus sends cartridge-space accesses to the cartridge

`Nes.cpuRead` at `$4018`–`$FFFF` is the cartridge's `cpuRead` with the open-bus value, and
changes nothing; `ppuPeek` below `$2000` (after the 14-bit mask) is the cartridge's `ppuRead`.
-/

namespace Nes.System.Proofs

open Nes.System

/-- A CPU read at `$4018` or above leaves the console unchanged and returns the cartridge's
answer, with the current open-bus value. -/
theorem cartBus_cpuRead (n : Nes) (a : UInt16) (ha : 0x4018 ≤ a) :
    n.cpuRead a = (n, n.cart.cpuRead a n.bus.last) := by
  have h : 0x4018 ≤ a.toNat := UInt16.le_iff_toNat_le.mp ha
  have h1 : ¬ a < 0x2000 := fun h' => by
    have := UInt16.lt_iff_toNat_lt.mp h'; simp at this; omega
  have h2 : ¬ a < 0x4000 := fun h' => by
    have := UInt16.lt_iff_toNat_lt.mp h'; simp at this; omega
  have h3 : ¬ a < 0x4018 := fun h' => by
    have := UInt16.lt_iff_toNat_lt.mp h'; simp at this; omega
  unfold Nes.cpuRead
  simp only [h1, h2, h3, ↓reduceIte]

/-- A PPU-bus read whose 14-bit address is below `$2000` is the cartridge's CHR read. -/
theorem cartBus_ppuPeek (cart : Nes.Cart.Cart) (ciram : ByteArray) (h : ciram.size = 2048)
    (a : UInt16) (ha : (a &&& 0x3FFF) < 0x2000) :
    Nes.ppuPeek cart ciram h a = cart.ppuRead (a &&& 0x3FFF) := by
  unfold Nes.ppuPeek
  simp only [ha, ↓reduceIte]

/-- The console bus sends cartridge-space reads to the cartridge (CPU side and PPU side). -/
theorem cart_bus :
    (∀ (n : Nes) (a : UInt16), 0x4018 ≤ a → n.cpuRead a = (n, n.cart.cpuRead a n.bus.last)) ∧
    (∀ (cart : Nes.Cart.Cart) (ciram : ByteArray) (h : ciram.size = 2048) (a : UInt16),
      (a &&& 0x3FFF) < 0x2000 → Nes.ppuPeek cart ciram h a = cart.ppuRead (a &&& 0x3FFF)) :=
  ⟨cartBus_cpuRead, cartBus_ppuPeek⟩

end Nes.System.Proofs
