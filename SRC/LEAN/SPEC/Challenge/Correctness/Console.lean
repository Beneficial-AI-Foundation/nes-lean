import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Console

namespace NesProofs

/-- The console's clocks start in step and stay in step (three picture dots per processor cycle); from a state whose picture-chip counters are in range, running k frames advances the frame counter by exactly k; and producing sound does not change how a frame runs. -/
theorem clocks_and_frames : NesSpec.clocks_and_frames := sorry

/-- Saving the complete state of the console and loading it again with the same game gives back exactly the same state, and two different states running the same game never produce the same save file. -/
theorem save_states : NesSpec.save_states := sorry

/-- A run is fully determined by the starting state and the controller inputs: the first k frames depend only on the first k inputs, a long run is a short run continued, and replaying a recorded input script reproduces the recorded frame fingerprints. -/
theorem replay : NesSpec.replay := sorry

/-- When a game copies a page of work memory to sprite memory (by writing to $4014) while no other copy, sample fetch or reset is in progress, the processor pauses for exactly 513 or 514 cycles and sprite memory then holds exactly that page. -/
theorem sprite_memory_copy : NesSpec.sprite_memory_copy := sorry

/-- The interrupt lines are wired as on the console: the processor's interrupt request is the cartridge's or the sound chip's request, its non-maskable interrupt is the picture chip's end-of-frame signal, and it sees the state after the picture chip's three dots of each cycle. While no reset or memory copy is in progress, the processor inside the whole console behaves like the stand-alone processor model, and, under the stated timing conditions, an end-of-frame interrupt raised during an instruction starts its handler within a bounded number of cycles. -/
theorem interrupt_wiring : NesSpec.interrupt_wiring := sorry

/-- Controllers are read as on the real console: after the game latches them, eight reads return the eight buttons in the standard order and later reads return 1; while the latch is held, reads return the live A button and change nothing. -/
theorem controllers : NesSpec.controllers := sorry

/-- The console's memory map repeats exactly where the real one does: the 2 KB work memory every 2 KB, the picture chip's 8 registers every 8 bytes, the video address space every 16 KB, the palette every 32 bytes (with the four shared background-colour entries), $3000-$3EFF repeats $2000-$2EFF, and the background screens according to the cartridge's mirroring setting. -/
theorem mirrored_addresses : NesSpec.mirrored_addresses := sorry

end NesProofs
