import PROOF.NesProofs.Bus.RomImmutable
import PROOF.NesProofs.Cart.Ines
import SPEC.NesSpec.SPECS_FOR_HUMANS.Security.GameFiles

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem rejects_non_nes_files : NesSpec.rejects_non_nes_files :=
  @Nes.Cart.parse_of_bad_magic

theorem game_cannot_change_its_cartridge : NesSpec.game_cannot_change_its_cartridge := by
  unfold NesSpec.game_cannot_change_its_cartridge
  exact ⟨@Nes.Cart.Cart.cpuWrite_rom,
    @Nes.Cart.Cart.ppuWrite_rom,
    @Nes.Cart.Cart.run_rom,
    @Nes.Cart.Cart.run_kind⟩

end NesProofs
