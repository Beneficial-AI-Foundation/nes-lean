import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Picture

namespace NesProofs

/-- Frames have the real console's timing: 89342 picture dots (one fewer on odd frames with rendering on), 29780 2/3 processor cycles, about 60.0988 frames per second; the end-of-frame flag is set at line 241 and cleared, with the sprite flags, at line 261. -/
theorem frame_timing : NesSpec.frame_timing := sorry

/-- Reading video memory through $2007 works as on the real chip: ordinary reads return the previously buffered byte and refill the buffer, palette reads return immediately, the address advances by 1 or 32, and two reads on consecutive cycles return the older buffered byte. -/
theorem video_memory_reads : NesSpec.video_memory_reads := sorry

/-- The picture chip's end-of-frame interrupt behaves as on the real chip: it fires when the end-of-frame period starts if the game enabled it, enabling it during that period fires it at once, and reading the status register one dot before suppresses it for that frame. -/
theorem frame_end_interrupt : NesSpec.frame_end_interrupt := sorry

/-- On each line the picture chip selects the first eight sprites (in sprite-memory order) that cover that line, copies them to its line buffer, and sets the sprite-overflow flag exactly as the real chip's documented (buggy) search does; the sprite-0 hit flag is cleared at the start of each frame. -/
theorem sprite_selection : NesSpec.sprite_selection := sorry

end NesProofs
