import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Picture

namespace NesProofs

/-- A picture-chip frame lasts 89342 dots, or 89341 on odd frames with rendering on (the skipped dot documented for the NTSC chip), both for the dots the console runs, with no processor access during the frame, and for the chip's timing step alone; at three dots per processor cycle that is 29780 2/3 processor cycles and about 60.0988 frames per second, computed, not measured. The end-of-frame flag is set at line 241, dot 1, unless a status read one dot before suppressed it, and cleared with the sprite flags at line 261, dot 1. On the dot the console runs, the interrupt output is set with the flag if the game enabled it and cleared with it. -/
theorem frames_have_console_timing : NesSpec.frames_have_console_timing := sorry

/-- A processor read of $2007 (or a mirror) goes to the picture chip's buffered read at the current processor cycle, and the console runs each frame as clock steps and, outside memory copies, gives the processor the byte on the bus. That read follows the documented behaviour of the real chip: below the palette it returns the previously buffered byte and refills the buffer, a palette read returns at once (top two bits from the data bus) and refills the buffer from the memory underneath, the address advances by 1 or 32, and a second read below the palette on the very next processor cycle returns the buffer from before the previous refill. Not modelled: the real chip's different address increment during rendering, and greyscale masking of palette reads. -/
theorem video_memory_reads_behave_as_on_chip : NesSpec.video_memory_reads_behave_as_on_chip := sorry

/-- The picture chip's end-of-frame interrupt output follows the documented NTSC behaviour, both on the dot the console runs and on the chip's timing step alone: it turns on at line 241, dot 1, exactly when the game has enabled it, and a status-register read one dot before keeps the flag and the output off until line 261, dot 1. A write to $2000 sets the output to on exactly when the value enables the interrupt and the end-of-frame flag is set, so turning it off and on again during that period fires it again. How the processor then takes the interrupt is not covered here. -/
theorem frame_end_interrupt_fires_as_on_chip : NesSpec.frame_end_interrupt_fires_as_on_chip := sorry

/-- Running the picture chip's sprite-search step for dots 1 to 256, from the start of a line, selects the first sprites (in sprite-memory order, at most eight) that cover that line, copies their four bytes each to the line buffer, and sets (never clears) the sprite-overflow flag exactly when the real chip's documented (buggy) search would. The picture chip's full per-dot step does the same during dots 1 to 256 on each visible line with rendering enabled, whatever it reads from video memory. The search always starts at sprite 0 (the real chip starts at the sprite-memory address, which is not modelled), and the picture chip's step clears the sprite-0 hit flag at dot 1 of the line before each frame (line 261). -/
theorem sprite_search_picks_first_eight_on_line : NesSpec.sprite_search_picks_first_eight_on_line := sorry

end NesProofs
