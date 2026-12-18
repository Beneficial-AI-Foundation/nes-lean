import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Console

namespace NesProofs

/-- The console's clocks start in step and stay in step (three picture dots per processor cycle); from a state whose picture-chip counters are in range, running k frames advances the frame counter by exactly k; and producing sound does not change how a frame runs. -/
theorem clocks_stay_in_step_and_count_frames : NesSpec.clocks_stay_in_step_and_count_frames := sorry

/-- Saving the complete state of the console and loading it again with the same game gives back exactly the same state, and two different states running the same game never produce the same save file. -/
theorem save_then_load_restores_state : NesSpec.save_then_load_restores_state := sorry

/-- A run is fully determined by the starting state and the controller inputs: the first k frames depend only on the first k inputs, a long run is a short run continued, and replaying a recorded input script reproduces the recorded frame fingerprints. -/
theorem runs_are_determined_by_inputs : NesSpec.runs_are_determined_by_inputs := sorry

/-- When the processor writes a page number below $20 (a page of work memory) to $4014 while no other memory copy is in progress, the sample channel is not playing a sample, and reset is not asserted, the processor pauses for exactly 513 cycles (514 if the write is on an odd cycle), the copy has then finished, and the console's clocks have advanced by exactly that many cycles. Sprite memory then holds the page's 256 bytes, written from the current sprite-memory address onward and wrapping around (so exactly that page when the address is 0), and the sprite-memory address ends where it started. -/
theorem sprite_copy_finishes_in_513_or_514_cycles : NesSpec.sprite_copy_finishes_in_513_or_514_cycles := sorry

/-- The interrupt lines are wired as on the console: in every cycle the processor's interrupt request is on exactly when the cartridge, the sound chip's frame sequencer or its sample channel requests one, its non-maskable interrupt is the picture chip's end-of-frame signal, and the console state it takes them from has just been produced by a picture-chip dot (how many dots ran before it in that cycle is not stated). While the reset line is off and no sprite-memory copy or sample fetch is in progress, the processor inside the whole console takes exactly the steps of the stand-alone processor model, fed with the lines and bus bytes the console presents. If the processor starts an instruction with its interrupt detectors idle, the end-of-frame signal rises during that instruction and stays on, the interrupt request stays constant, no reset, copy or sample fetch happens, every byte it reads equals what the stand-alone processor would read from a memory image updated by its own writes, and no stopping instruction is fetched, then within a bounded number of cycles it starts the handler whose address is stored at $FFFA, with interrupts masked. -/
theorem interrupt_lines_wired_as_on_console : NesSpec.interrupt_lines_wired_as_on_console := sorry

/-- Controllers are read as on the real console: after the game latches them, eight reads return the eight buttons in the standard order and later reads return 1; while the latch is held, reads return the live A button and change nothing. -/
theorem controller_reads_return_buttons_in_order : NesSpec.controller_reads_return_buttons_in_order := sorry

/-- The console's memory map repeats exactly where the real one does: the 2 KB work memory every 2 KB, the picture chip's 8 registers every 8 bytes, the video address space every 16 KB, the palette every 32 bytes (with the four shared background-colour entries), $3000-$3EFF repeats $2000-$2EFF, and the background screens according to the cartridge's mirroring setting. -/
theorem memory_map_mirrors_as_on_console : NesSpec.memory_map_mirrors_as_on_console := sorry

end NesProofs
