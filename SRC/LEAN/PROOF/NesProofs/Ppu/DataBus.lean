import CODE.Nes

/-!
# `Nes.System.Proofs.DataBus` — `$2007` reads on the console bus

* `nes_cpuRead_2007`: a console read of `$2000`–`$3FFF` whose low three address bits are 7
  (`$2007` and its mirrors) is the picture chip's buffered read `read2007At` at the current
  processor cycle, reading the console's video memory (`ppuPeek`) and palette (`palPeek`);
  only the picture chip's state changes.
-/

namespace Nes.System.Proofs.DataBus

open Nes.System

/-- A console read of a `$2007` mirror is the picture chip's `read2007At` at `clkCpu`. -/
theorem nes_cpuRead_2007 :
    ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 → a &&& 7 = 7 →
      n.cpuRead a =
        ({ n with ppu := (Nes.Ppu.State.read2007At n.clkCpu
            (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
            (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).1 },
          (Nes.Ppu.State.read2007At n.clkCpu
            (fun x => Nes.ppuPeek n.cart n.ciram n.ciram_size x)
            (fun i => Nes.palPeek n.pal n.pal_size i) n.ppu).2) := by
  intro n a h1 h2 h7
  have hlo : ¬ a < 0x2000 := by
    intro h; exact absurd (UInt16.lt_of_lt_of_le h h1) (UInt16.lt_irrefl _)
  unfold Nes.cpuRead Nes.Ppu.State.cpuRead
  simp only [hlo, h2, ↓reduceIte, h7]
  rfl

end Nes.System.Proofs.DataBus
