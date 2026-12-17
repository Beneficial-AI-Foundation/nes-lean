import PROOF.NesProofs.Bus.RomImmutable
import PROOF.NesProofs.Cart.Ines
import PROOF.NesProofs.System.CartridgeKept
import SPEC.NesSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.GameFiles

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem rejects_non_nes_files : NesSpec.rejects_non_nes_files := by
  intro b hb bad
  have hp := Nes.Cart.parse_of_bad_magic b hb bad
  refine ⟨hp, fun c h => ?_⟩
  simp [Nes.Cart.Cart.load, Nes.Cart.Rom.load, hp, bind, Except.bind] at h

theorem game_cannot_change_its_cartridge : NesSpec.game_cannot_change_its_cartridge := by
  unfold NesSpec.game_cannot_change_its_cartridge
  exact ⟨@Nes.Cart.Cart.cpuWrite_rom,
    @Nes.Cart.Cart.ppuWrite_rom,
    @Nes.Cart.Cart.run_rom,
    @Nes.Cart.Cart.run_kind,
    Nes.System.Proofs.CartridgeKept.console_keeps_cartridge⟩

end NesProofs
