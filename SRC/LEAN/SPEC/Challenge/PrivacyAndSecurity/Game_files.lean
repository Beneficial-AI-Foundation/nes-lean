import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.GameFiles

namespace NesProofs

/-- A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected by the header parser and by the loader `Cart.load` that `nes run` and the players use, so it is never loaded as a game. -/
theorem rejects_non_nes_files : NesSpec.rejects_non_nes_files := sorry

/-- Cartridge reads and writes, individual console clock steps, any number of steps and frames with or without sound preserve the original game data and cartridge chip type. A warm reset or a change of controller buttons leaves the entire cartridge unchanged. -/
theorem game_cannot_change_its_cartridge : NesSpec.game_cannot_change_its_cartridge := sorry

end NesProofs
