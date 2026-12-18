import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Processor

namespace NesProofs

/-- On flat memory (a plain 64 KB array, not the console's bus) with no interrupt requested, the cycle-by-cycle processor model runs any instruction of a running processor, from an instruction boundary, to exactly the same registers, memory and cycle count as the instruction-level model. This is stated for each kind of instruction (loads, arithmetic, stores, read-modify-write, conditional branches, jumps, subroutine calls and returns, BRK and RTI, stack operations, and the instructions that stop the chip) and for every instruction at once, including subroutine calls whose pushes overwrite their own operand. That the console's clocked processor core runs these same steps is not proved yet (Correctness README, open obligations). -/
theorem cycle_model_matches_instruction_model : NesSpec.cycle_model_matches_instruction_model := sorry

/-- 31 recorded test cases from the public SingleStepTests suite (one per instruction type: loads, stores, arithmetic, logic, compares, shifts, jumps, calls, stack operations, interrupts, flags, transfers, two unofficial instructions and a stopping instruction) give exactly the recorded registers, listed memory bytes and cycle count in the instruction-level processor model, on flat memory holding the case's starting bytes, whatever the rest of memory holds. The cases are checked against that model only, not against the cycle-by-cycle core the console runs (see the Correctness README's open obligations). -/
theorem recorded_processor_tests_pass : NesSpec.recorded_processor_tests_pass := sorry

/-- The reference definitions of the processor's arithmetic are right: addition with carry gives the true sum modulo 256 and sets the carry, overflow, zero and negative flags exactly as the documentation says; subtraction is addition of the inverted number; comparisons set the flags from the difference; and shifts and rotates double, halve and undo each other as documented. -/
theorem arithmetic_is_correct : NesSpec.arithmetic_is_correct := sorry

/-- The fast versions of compare, shifts, rotates, bit test, increment and decrement that the emulator runs give exactly the same results as their reference definitions, for every input. (Addition and subtraction with carry, and the zero and negative flag update, are covered by a separate spec on fast addition and subtraction.) -/
theorem fast_arithmetic_matches_reference : NesSpec.fast_arithmetic_matches_reference := sorry

/-- The fast addition and subtraction with carry that the emulator runs give exactly the same result, carry and overflow as their reference definitions for every pair of bytes and every carry-in; and the processor's zero/negative flag update writes exactly the status byte of the fast update, which sets the zero and negative flags as the reference flag update does and leaves the carry, interrupt-disable, decimal and overflow flags unchanged. -/
theorem fast_add_subtract_matches_reference : NesSpec.fast_add_subtract_matches_reference := sorry

/-- Every one of the 256 instruction bytes decodes to an instruction; exactly 12 of them stop the processor, as on the real chip; for the official instructions the decoding table agrees with a second decoder that reads the bit pattern of the byte, which recognises exactly the official ones. -/
theorem instruction_bytes_decode_as_documented : NesSpec.instruction_bytes_decode_as_documented := sorry

/-- For all 256 instruction bytes, the cycle count in the timing table matches the documented formula, and the extra cycle for crossing a 256-byte page is charged exactly to the reading instructions with an indexed address. -/
theorem instruction_cycle_counts_match_formula : NesSpec.instruction_cycle_counts_match_formula := sorry

/-- Addresses are computed as on the real chip: zero-page addresses and pointers wrap within the first 256 bytes, indexed addresses report page crossings correctly, branches jump forward or backward by their offset, and the program counter wraps from $FFFF to $0000. In the instruction-level model, executing an instruction takes the table's cycle count plus the documented extra cycles for page crossings and taken branches. -/
theorem addresses_and_cycle_counts_as_documented : NesSpec.addresses_and_cycle_counts_as_documented := sorry

/-- Pushing a byte on the stack and pulling it again gives back the byte and the processor state, and changes only that stack cell. PHA followed by PLA restores the processor apart from moving past both instructions and setting the zero and negative flags, in 7 cycles (provided the PLA instruction itself is not stored in the stack cell written). -/
theorem stack_pull_returns_pushed_byte : NesSpec.stack_pull_returns_pushed_byte := sorry

end NesProofs
