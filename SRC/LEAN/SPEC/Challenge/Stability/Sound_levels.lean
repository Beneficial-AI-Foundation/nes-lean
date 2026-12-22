import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Stability.SoundLevels

namespace NesProofs

/-- The sound chip's sample channel always outputs a level between 0 and 127, and for all channel levels in their ranges (0 to 15 for the tone, triangle and noise channels, 0 to 127 for the sample channel) the exact mixing formula on NESdev's page 'APU Mixer' lies between 0 and 1. The emulator does not run that formula: its output sample takes the current outputs of all five channels and adds the two entries they pick from its two lists of 16-bit mixing levels, capping the sum at 65535, so it saturates and never wraps. Those lists are within half a 16-bit step of the exact formula for the two tone channels and within 0.013 of it for the triangle, noise and sample channels. -/
theorem sound_levels_in_range : NesSpec.sound_levels_in_range := sorry

end NesProofs
