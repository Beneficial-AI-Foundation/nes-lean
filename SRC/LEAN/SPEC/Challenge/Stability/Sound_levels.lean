import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.SoundLevels

namespace NesProofs

/-- The sound output never goes out of range: the sample channel's level is always between 0 and 127, and for all channel levels in their ranges the mixed output lies between 0 and 1. -/
theorem sound_levels_in_range : NesSpec.sound_levels_in_range := sorry

end NesProofs
