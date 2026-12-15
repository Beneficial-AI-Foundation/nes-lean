import Challenge.Definitions.NesSpec.SPECS_FOR_HUMANS.Correctness.Interrupts

namespace NesProofs

/-- While the interrupt-disable flag is set and no instruction clears it (CLI, PLP or RTI), an ordinary interrupt request is never taken, whatever the interrupt lines do. -/
theorem interrupt_masking : NesSpec.interrupt_masking := sorry

/-- When a non-maskable interrupt arrives while a BRK or an ordinary interrupt is starting, the processor behaves like the real chip: if it arrives before the address is fetched it takes over (the NMI handler runs and the NMI is consumed); if it arrives later the original handler starts and the NMI stays pending; with no NMI the ordinary interrupt handler at $FFFE runs. -/
theorem nmi_hijack : NesSpec.nmi_hijack := sorry

/-- A non-maskable interrupt is never lost: once the signal's edge is seen it stays pending until it is served, and an NMI arriving during an ordinary interrupt sequence starts the NMI handler (from the address stored at $FFFA, with interrupts masked) within a bounded number of cycles. -/
theorem nmi_latency : NesSpec.nmi_latency := sorry

end NesProofs
