import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Security.GameFiles

namespace NesProofs

/-- A file of at least 4 bytes that does not start with the NES file signature ('NES' followed by byte $1A) is rejected and never loaded as a game. -/
theorem rejects_non_nes_files : NesSpec.rejects_non_nes_files := sorry

/-- Nothing a game does can change the game data it was loaded from or the type of its cartridge: every write by the processor or the picture chip to the cartridge leaves the read-only game data unchanged, and so does any sequence of reads and writes. -/
theorem game_cannot_change_its_cartridge : NesSpec.game_cannot_change_its_cartridge := sorry

end NesProofs
