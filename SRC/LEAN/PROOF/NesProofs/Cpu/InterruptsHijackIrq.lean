import PROOF.NesProofs.Cpu.InterruptsLatency

/-!
# `Nes.Cpu.Proofs.InterruptsHijackIrq` — T-CPU-7: an NMI arriving during an IRQ sequence

## Spec

* `T_CPU_7_hijack_irq`: an IRQ sequence requested at a boundary (pushes on, no RESET pending,
  NMI line low with no edge latched, poll latches clear as after `ack`), with the NMI line
  asserted from its 1-based cycle `j ≥ 1` on (`hjNmiFrom j irq`, IRQ line arbitrary): after
  7 cycles the stack holds `PCH, PCL, P|$20`, `SP - 3`, I = 1, and `PC = mem16[$FFFA]` if
  `j ≤ 4` (hijacked; the NMI is consumed) or `mem16[$FFFE]` if `j ≥ 5` (the vector was chosen
  in cycle 5); the NMI is still pending exactly when `5 ≤ j ≤ 7`; no sequence and no RESET is
  requested. It is `lat_irq_from`, stated as a theorem of its own.
-/

namespace Nes.Cpu.Proofs
open Nes Nes.Cpu IntState MicroState Refinement

/-- **T-CPU-7 (hijack, IRQ sequence).** An IRQ sequence with the NMI edge in its cycle `j ≥ 1`:
after 7 cycles it ends at `mem16[$FFFA]` for `j ≤ 4` (hijacked) and at `mem16[$FFFE]` for
`j ≥ 5`, and the NMI is still pending exactly when `5 ≤ j ≤ 7`. -/
theorem T_CPU_7_hijack_irq (c : Core) (irq : Nat → Bool) (m : Mem) (j : Nat)
    (hpos : c.ms.pos = 0) (hint : c.ms.intPending = true) (hsw : c.ms.suppressWrites = false)
    (hkind : c.kind = .irq) (hpend : c.ints.nmiPending = false)
    (hprev : c.ints.nmiPrev = false) (hpoll : c.ints.pollNmi = false)
    (hpirq : c.ints.pollIrq = false) (hrst : c.ints.resetPending = false) (hj : 1 ≤ j) :
    let s := c.ms.cpu
    let m' := entryMem s m (s.p ||| 0x20)
    let v : UInt16 := if j ≤ 4 then 0xFFFA else 0xFFFE
    let r := runSched 7 (hjNmiFrom j irq) c m
    r.2 = m' ∧ r.1.ms.pos = 0 ∧
      r.1.ms.cpu = entryCpu s (UInt16.ofLoHi (m'.read v) (m'.read (v + 1))) ∧
      r.1.ints.nmiPending = decide (5 ≤ j ∧ j ≤ 7) ∧
      r.1.ms.intPending = false ∧ r.1.ints.resetPending = false :=
  lat_irq_from c irq m j hpos hint hsw hkind hpend hprev hpoll hpirq hrst hj

end Nes.Cpu.Proofs
