import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.SoundLevels

namespace NesProofs

/-- The sound chip's sample channel always outputs a level between 0 and 127. For all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel), the exact documented mixing formula lies between 0 and 1. That bound is about the exact formula, a reference the emulator does not run: the emulator mixes with 16-bit lookup tables instead. -/
theorem sound_levels_in_range : NesSpec.sound_levels_in_range := sorry

end NesProofs
