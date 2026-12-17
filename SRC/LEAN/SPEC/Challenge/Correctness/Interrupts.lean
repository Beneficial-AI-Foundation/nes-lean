import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Interrupts

namespace NesProofs

/-- While the interrupt-disable flag is set and no instruction clears it (CLI, PLP or RTI), an ordinary interrupt request is never taken, whatever the interrupt lines do. -/
theorem interrupt_masking : NesSpec.interrupt_masking := sorry

/-- In the processor's interrupt logic, a BRK or ordinary interrupt sequence that chooses its handler address while a non-maskable interrupt (NMI) is pending takes the NMI address at $FFFA and consumes the NMI, as documented for the real chip; with no NMI pending or arriving, an ordinary interrupt chooses $FFFE. In the processor core on flat memory, a BRK instruction whose NMI arrives after the address was chosen (cycle 5 or later) starts the handler at the address stored at $FFFE, and an NMI that arrived by cycle 7 is still pending afterwards. This later-arrival case is proved for BRK only; for an ordinary interrupt only the choice of address is proved. -/
theorem nmi_hijack : NesSpec.nmi_hijack := sorry

/-- In the processor's interrupt logic, once the edge of a non-maskable interrupt (NMI) is seen, any number of further cycles without an interrupt entry leave it pending, so the next polling cycle selects the NMI (or a reset) for the following instruction boundary. In the processor core on flat memory, an NMI that arrives during an ordinary interrupt sequence and stays asserted, with the ordinary interrupt line held steady, starts the NMI handler (at the address stored at $FFFA, with interrupts masked) within 22 cycles of its arrival, provided the ordinary handler's first instruction is not one that stops the processor. NMIs arriving at other times are not covered by this bound. -/
theorem nmi_latency : NesSpec.nmi_latency := sorry

end NesProofs
