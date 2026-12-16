import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.ProgramReasoning

namespace NesProofs

/-- The rules the project provides for proving facts about 6502 programs (consequence, frame, branch, loop with a backward branch, one instruction) are sound: a fact proved with them means the processor model really runs from the start condition to the stated exit address and final condition. -/
theorem program_reasoning_rules : NesSpec.program_reasoning_rules := sorry

/-- Example 6502 programs are proved correct on the processor model: a load-and-store program writes 5 to address $10, and a homebrew timing routine classifies the three console regions' loop counts as NTSC, PAL and Dendy. -/
theorem example_programs : NesSpec.example_programs := sorry

end NesProofs
