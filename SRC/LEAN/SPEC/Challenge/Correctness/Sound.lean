import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Sound

namespace NesProofs

/-- The sound chip's sample channel, started while idle with looping off, reads exactly 16 × its length setting + 1 bytes and then stops, raising its interrupt if that is enabled; a looping sample restarts from its start address instead, and the read address wraps from $FFFF to $8000. The function that gives the processor pause per fetched byte returns 4 cycles, 3 on a 'get' cycle or during a processor write (4 if both), and 2 during a sprite-memory copy, as documented for the real chip. The console always calls it as if no processor write or sprite-memory copy were in progress, so its 2-cycle and processor-write cases are never used. -/
theorem sample_channel_reads_its_length_then_stops : NesSpec.sample_channel_reads_its_length_then_stops := sorry

/-- The sound frame sequencer clocks the sound units at the documented cycles in both its 4-step and 5-step modes, repeats exactly, raises and clears its interrupt as documented, and restarts promptly when the mode register is written. -/
theorem frame_sequencer_clocks_on_documented_cycles : NesSpec.frame_sequencer_clocks_on_documented_cycles := sorry

/-- The note lengths the sound chip loads are the documented 32-entry table, a halted length counter does not count down, and a volume envelope counts down from 15 to 0 one step at a time, then restarts at 15 when looping or stays at 0. A tone channel's sweep unit silences it exactly when its period is below 8 or its target period is above $7FF, and when sweeping down (with a nonzero shift and period) the first tone channel subtracts one more than the second, as documented for the real chip. In the noise generator's long mode, started from 1, the sequence first returns to 1 after exactly 32767 steps; the short mode is not covered. -/
theorem tone_and_noise_units_behave_as_documented : NesSpec.tone_and_noise_units_behave_as_documented := sorry

/-- The exact documented mixing formula never gets quieter when any channel's level goes up. The two documented lists of 16-bit mixing levels are that formula scaled to 16 bits and rounded: the 31 levels for the two tone channels are within half a 16-bit step of the exact formula, and the 203 levels for the triangle, noise and sample channels are within 0.013 of it for every combination of their levels. -/
theorem mixing_levels_follow_documented_formula : NesSpec.mixing_levels_follow_documented_formula := sorry

/-- The two lookup tables the running emulator reads when it mixes hold exactly the documented lists of 16-bit mixing levels, in order: 31 levels for the two tone channels and 203 for the triangle, noise and sample channels. -/
theorem emulator_mixing_tables_hold_documented_levels : NesSpec.emulator_mixing_tables_hold_documented_levels := sorry

/-- The emulator's mixing function never overflows: for any five channel levels, its 16-bit output is the tone-channel mixing level picked by the sum of the two tone levels plus the other channels' mixing level picked by 3 × triangle + 2 × noise + sample, capped at 65535. Each channel level is first taken modulo 16 (modulo 128 for the sample channel), and the mixing levels are those of the documented lists. -/
theorem mixing_function_never_overflows : NesSpec.mixing_function_never_overflows := sorry

/-- The sound chip's output sample is the emulator's mixing function applied to the current outputs of its five channels: the two tone channels, the triangle, the noise and the sample channel, in that order. -/
theorem output_sample_mixes_all_five_channels : NesSpec.output_sample_mixes_all_five_channels := sorry

end NesProofs
