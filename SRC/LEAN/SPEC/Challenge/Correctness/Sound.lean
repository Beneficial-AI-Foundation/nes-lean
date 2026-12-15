import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Sound

namespace NesProofs

/-- The sample (DMC) channel reads its sample as on the real chip: it reads exactly the programmed number of bytes, wraps its address from $FFFF to $8000, restarts or stops (with an optional interrupt) at the end, and pauses the processor for 2 to 4 cycles for each byte fetched, depending on what the processor is doing, as documented. -/
theorem sample_channel : NesSpec.sample_channel := sorry

/-- The sound frame sequencer clocks the sound units at the documented cycles in both its 4-step and 5-step modes, repeats exactly, raises and clears its interrupt as documented, and restarts promptly when the mode register is written. -/
theorem frame_sequencer : NesSpec.frame_sequencer := sorry

/-- The tone and noise channels' building blocks work as documented: note lengths come from the documented table and halted lengths do not count down, volume envelopes count down from 15 and loop or stop, the sweep unit silences out-of-range notes and the two tone channels sweep down slightly differently as on the real chip, and the noise generator repeats only after 32767 steps. -/
theorem tone_and_noise_channels : NesSpec.tone_and_noise_channels := sorry

/-- Mixing the channels follows the documented formula: turning any channel up never makes the output quieter, and the emulator's mixing tables match the exact formula to within half a 16-bit step for the tone channels and 0.013 for the others. -/
theorem mixing : NesSpec.mixing := sorry

/-- The two mixing tables the emulator uses at run time hold exactly the documented 16-bit levels: the pulse table is the 31 values of `pulseLevels` and the tnd table the 203 values of `tndLevels`, in order. -/
theorem runtime_tables : NesSpec.runtime_tables := sorry

/-- The mixer the emulator runs saturates: for any five channel levels (each a byte), its 16-bit output is the pulse level selected by the sum of the two pulse levels (low 4 bits each) plus the tnd level selected by 3 × triangle + 2 × noise (low 4 bits each) + DMC (low 7 bits), capped at 65535; it never wraps. -/
theorem sample_formula : NesSpec.sample_formula := sorry

/-- The APU's output sample is the mixer applied to the current outputs of its five channels: pulse 1, pulse 2, triangle, noise and DMC, in that order. -/
theorem sample_wiring : NesSpec.sample_wiring := sorry

end NesProofs
