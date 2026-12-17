import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Processor

namespace NesProofs

/-- On flat memory (a plain 64 KB array; the console's cartridge and device memory are not flat memory) with the interrupt lines idle, from an instruction boundary of a running processor, the cycle-by-cycle model runs any instruction to exactly the same registers, memory and cycle count as the instruction-level model, and the clocked core the console runs, run for that many cycles, ends at an instruction boundary with the same registers and memory. This is stated for each kind of instruction (loads, arithmetic, stores, read-modify-write, conditional branches, jumps, subroutine calls and returns, BRK and RTI, stack operations, and the instructions that stop the chip) and for every instruction at once, and holds for subroutine calls even when the call's pushes overwrite their own operand. The console runs each frame as clock steps, and while the reset line is off and no sprite-memory copy or sample fetch is in progress its processor is that clocked core, fed with the interrupt lines and bus bytes the console presents. -/
theorem cycle_model_matches_instruction_model : NesSpec.cycle_model_matches_instruction_model := sorry

/-- 31 test cases taken from the public SingleStepTests suite (nes6502 version 1, the first case of each file except for a taken, page-crossing branch), covering loads, stores, arithmetic, logic, compares, shifts, increments and decrements, a branch, jumps, calls and returns, stack operations, the software interrupt and its return, flag and transfer instructions, two unofficial instructions and a stopping instruction, give exactly the recorded registers, the recorded memory cells and the recorded cycle count in the emulator's instruction-level processor model, for every flat memory that holds the case's initial cells. Memory cells the case does not record are not checked. The cases are checked against that model only, not against the cycle-by-cycle core the console runs (see the Correctness README's open obligations). -/
theorem recorded_processor_tests_pass : NesSpec.recorded_processor_tests_pass := sorry

/-- The reference definitions of the processor's arithmetic are right: addition with carry gives the true sum modulo 256 and sets the carry, overflow, zero and negative flags exactly as the documentation says; subtraction is addition of the inverted number; and comparisons set the flags from the difference. Shifts double or halve a byte, rotates do the same but bring the old carry into the freed bit, each puts the bit shifted out into the carry, and the two rotates undo each other. -/
theorem arithmetic_is_correct : NesSpec.arithmetic_is_correct := sorry

/-- The fast versions of compare, shifts, rotates, bit test, increment and decrement that the emulator runs give exactly the same results as their reference definitions, for every input. (Addition and subtraction with carry, and the zero and negative flag update, are covered by a separate spec on fast addition and subtraction.) -/
theorem fast_arithmetic_matches_reference : NesSpec.fast_arithmetic_matches_reference := sorry

/-- The fast addition and subtraction with carry that the emulator runs give exactly the same result, carry and overflow as their reference definitions for every pair of bytes and every carry-in; and the processor's zero/negative flag update writes exactly the status byte of the fast update, which sets the zero and negative flags as the reference flag update does and leaves the carry, interrupt-disable, decimal and overflow flags unchanged. -/
theorem fast_add_subtract_matches_reference : NesSpec.fast_add_subtract_matches_reference := sorry

/-- Every one of the 256 instruction bytes decodes to an instruction; exactly 12 of them stop the processor, as on the real chip; for the official instructions the decoding table agrees with a second decoder that reads the bit pattern of the byte, which recognises exactly the official ones. -/
theorem instruction_bytes_decode_as_documented : NesSpec.instruction_bytes_decode_as_documented := sorry

/-- For all 256 instruction bytes, the cycle count in the instruction table matches the documented formula (3 cycles for the stopping instructions, as the SingleStepTests data records), and the table marks the extra cycle for crossing a 256-byte page exactly on the reading instructions with an indexed address (absolute,X; absolute,Y; (zero page),Y). -/
theorem instruction_cycle_counts_match_formula : NesSpec.instruction_cycle_counts_match_formula := sorry

/-- Addresses are computed as on the real chip: zero-page addresses and pointers wrap within the first 256 bytes, indexed addresses report page crossings correctly, branches jump forward or backward by their offset, and the program counter wraps from $FFFF to $0000. In the instruction-level model, executing an instruction takes the table's cycle count plus the documented extra cycles for page crossings and taken branches. -/
theorem addresses_and_cycle_counts_as_documented : NesSpec.addresses_and_cycle_counts_as_documented := sorry

/-- Pushing a byte on the stack and pulling it again gives back the byte and the processor state, and changes only that stack cell. PHA followed by PLA restores the processor apart from moving past both instructions and setting the zero and negative flags, in 7 cycles (provided the PLA instruction itself is not stored in the stack cell written). -/
theorem stack_pull_returns_pushed_byte : NesSpec.stack_pull_returns_pushed_byte := sorry

end NesProofs
