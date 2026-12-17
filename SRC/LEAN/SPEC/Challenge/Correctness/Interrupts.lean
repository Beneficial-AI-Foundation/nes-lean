import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Interrupts

namespace NesProofs

/-- While the interrupt-disable flag is set and no instruction clears it (CLI, PLP or RTI), an ordinary interrupt request is never taken, with no request already latched and no ordinary interrupt sequence under way at the start, whatever the interrupt lines do. This holds for the processor on its own and for the processor inside the whole console while the reset line is off and no sprite-memory copy or sample fetch is in progress; the console runs each frame as such clock steps. A request already latched at the start is not covered. -/
theorem masked_interrupt_requests_never_taken : NesSpec.masked_interrupt_requests_never_taken := sorry

/-- In the processor's interrupt logic, a BRK or ordinary interrupt sequence that chooses its handler address while a non-maskable interrupt (NMI) is pending takes the NMI address at $FFFA and consumes the NMI, as documented for the real chip; with no NMI pending or arriving, an ordinary interrupt chooses $FFFE. In the processor core on flat memory, a BRK instruction or an ordinary interrupt sequence takes 7 cycles and pushes the return address and status, and an NMI whose line goes active in cycles 1 to 4 of it and stays active (for BRK, also one already pending) takes over: the handler starts at the address stored at $FFFA. If the NMI arrives in cycles 5 to 7, too late for the address chosen in cycle 5, the original handler starts at the address stored at $FFFE and the NMI stays pending. -/
theorem pending_nmi_takes_over_interrupt_vector : NesSpec.pending_nmi_takes_over_interrupt_vector := sorry

/-- In the processor's interrupt logic, once the edge of a non-maskable interrupt (NMI) is seen, any number of further cycles without an interrupt entry leave it pending, so the next polling cycle selects the NMI (or a reset) for the following instruction boundary. In the processor core on flat memory, an NMI that arrives during an ordinary interrupt sequence and stays asserted, with the ordinary interrupt line held steady, starts the NMI handler (at the address stored at $FFFA, with interrupts masked) within 22 cycles of its arrival, provided the ordinary handler's first instruction is not one that stops the processor. NMIs arriving at other times are not covered by this bound. -/
theorem nmi_stays_pending_until_served : NesSpec.nmi_stays_pending_until_served := sorry

end NesProofs
