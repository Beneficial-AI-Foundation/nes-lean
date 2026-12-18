import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Picture

namespace NesProofs

/-- Frames have the real console's timing: 89342 picture dots (one fewer on odd frames with rendering on), 29780 2/3 processor cycles, about 60.0988 frames per second; the end-of-frame flag is set at line 241 and cleared, with the sprite flags, at line 261. -/
theorem frames_have_console_timing : NesSpec.frames_have_console_timing := sorry

/-- Reading video memory through $2007 works as on the real chip: ordinary reads return the previously buffered byte and refill the buffer, palette reads return immediately, the address advances by 1 or 32, and two reads on consecutive cycles return the older buffered byte. -/
theorem video_memory_reads_behave_as_on_chip : NesSpec.video_memory_reads_behave_as_on_chip := sorry

/-- The picture chip's end-of-frame interrupt behaves as on the real chip: it fires when the end-of-frame period starts if the game enabled it, enabling it during that period fires it at once, and reading the status register one dot before suppresses it for that frame. -/
theorem frame_end_interrupt_fires_as_on_chip : NesSpec.frame_end_interrupt_fires_as_on_chip := sorry

/-- Running the picture chip's sprite-search step for dots 1 to 256, from the start of a line, selects the first sprites (in sprite-memory order, at most eight) that cover that line, copies their four bytes each to the line buffer, and sets (never clears) the sprite-overflow flag exactly when the real chip's documented (buggy) search would. The picture chip's step clears the sprite-0 hit flag at dot 1 of the line before each frame (line 261). That the picture chip's full per-dot step runs the search this way is proved only with a tactic this project does not count (see the Correctness README). -/
theorem sprite_search_picks_first_eight_on_line : NesSpec.sprite_search_picks_first_eight_on_line := sorry

end NesProofs
