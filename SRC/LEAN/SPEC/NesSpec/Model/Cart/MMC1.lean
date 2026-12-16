import CODE.Nes.Cart.Mapper

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Cart.MMC1`. -/

namespace Nes.Cart.Mmc1
/-- The 5-bit value carried by five serial writes (bit 0 of each, first write = bit 0). -/
def serialValue (v₁ v₂ v₃ v₄ v₅ : UInt8) : UInt8 :=
  (v₁ &&& (1 : UInt8)) ||| ((v₂ &&& (1 : UInt8)) <<< (1 : UInt8)) |||
    ((v₃ &&& (1 : UInt8)) <<< (2 : UInt8)) ||| ((v₄ &&& (1 : UInt8)) <<< (3 : UInt8)) |||
    ((v₅ &&& (1 : UInt8)) <<< (4 : UInt8))
end Nes.Cart.Mmc1
