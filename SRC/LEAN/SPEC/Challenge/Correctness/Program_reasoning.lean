import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.ProgramReasoning

namespace NesProofs

/-- The rules the project provides for proving facts about 6502 programs (consequence, frame, branch, loop with a backward branch, one instruction) are sound: a fact proved with them means the processor model really runs from the start condition to the stated exit address and final condition. -/
theorem program_proof_rules_are_sound : NesSpec.program_proof_rules_are_sound := sorry

/-- Example 6502 programs are proved correct on the processor model: a load-and-store program writes 5 to address $10, and a homebrew timing routine (getTVSystem from the spritecans demo), run on the processor model from its own bytes, classifies the NTSC, PAL and Dendy loop counts as 0, 1 and 2: entered at its counting loop after the NMI, with the count one below that region's count, it reaches its return instruction with that number in A. Not covered: the wait for an NMI before counting starts and the NMI itself (the processor model has no interrupts), and the return instruction, which is not run. -/
theorem example_programs_are_correct : NesSpec.example_programs_are_correct := sorry

end NesProofs
