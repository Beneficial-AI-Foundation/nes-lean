import CODE.Nes.Cpu.Micro
import PROOF.NesProofs.Cpu.Refinement.CoreRuns
import PROOF.NesProofs.Cpu.InterruptsLatency

/-!
# `Nes.Cpu.Proofs.DecodeHalt` — which opcode bytes stop the processor, on the micro-machine

## Spec

* `T_CPU_3_jam_bytes`: the decode table's entry is `JAM` exactly for the 12 bytes
  `$02 $12 $22 $32 $42 $52 $62 $72 $92 $B2 $D2 $F2`, written out as literals here (not through
  `jamOpcodes`).
* `T_CPU_3_halt_uop`: the micro-program of a byte contains the halting micro-op `jamHalt`
  exactly when the byte decodes to `JAM`.
* `T_CPU_3_pos_inv`: one cycle of the micro-machine (`MicroState.complete`, which
  `Core.complete` calls every cycle) keeps the position inside the current micro-program.
* `T_CPU_3_halt_jam`: if a running processor whose position is inside its micro-program is
  halted by one cycle, the current opcode decodes to `JAM`.
* `T_CPU_3_halt_does`: a cycle that runs `jamHalt` halts the processor.

## Proof

The two table facts are `decide +kernel` over the 256 bytes. The cycle facts use the
refinement lemmas: `complete_spec` and `uops_size_le`/`uops_size_pos` for the position,
`lat_exec_halted` (every micro-op except `jamHalt` keeps `halted`), and the fact that
`advance` changes only the position.
-/

namespace Nes.Cpu.Proofs.DecodeHalt
open Nes Nes.Cpu MicroState
open Nes.Cpu.Proofs.Refinement Nes.Cpu.Proofs.Refinement.CoreRuns

/-- `JAM` decodes from exactly these 12 bytes, written out. -/
theorem T_CPU_3_jam_bytes : ∀ i : Fin 256, (decodeFin i).instr = .JAM ↔
    i.val ∈ [0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2] := by
  decide +kernel

private theorem dh_halt_uop_table : ∀ i : Fin 256,
    (MicroOp.jamHalt ∈ (uopTable.get i).toList ↔ (decodeFin i).instr = .JAM) := by
  decide +kernel

/-- The micro-program of a byte contains `jamHalt` exactly when the byte decodes to `JAM`. -/
theorem T_CPU_3_halt_uop :
    ∀ op : UInt8, MicroOp.jamHalt ∈ (uops op).toList ↔ (decode op).instr = .JAM := by
  intro op
  exact dh_halt_uop_table ⟨op.toNat, op.toNat_lt⟩

private theorem dh_advance_cpu (ms : MicroState) : ms.advance.cpu = ms.cpu := by
  simp only [advance]

private theorem dh_complete_mid_cpu (ms : MicroState) (v : UInt8) (h : ms.pos ≠ 0) :
    (ms.complete v).cpu = (ms.exec ms.curOp v).cpu := by
  rw [lat_complete_mid ms v h, dh_advance_cpu]

/-- One cycle keeps the position inside the current micro-program. -/
theorem T_CPU_3_pos_inv : ∀ (ms : MicroState) (v : UInt8),
    ms.pos.toNat ≤ (uops ms.op).size →
      (ms.complete v).pos.toNat ≤ (uops (ms.complete v).op).size := by
  intro ms v hle
  by_cases hp : ms.pos = 0
  · unfold MicroState.complete
    simp only [hp, beq_self_eq_true, ↓reduceIte]
    split
    · simpa using uops_size_pos 0
    · split
      · simp [hp]
      · simpa using uops_size_pos v
  · have h := complete_spec ms v hp
    rcases h with ⟨hop, h0 | ⟨_, hle'⟩⟩
    · rw [h0]; simp
    · rw [hop]; exact hle'

/-- A running processor halted by one cycle, with its position inside the program, was
running a `JAM` opcode. -/
theorem T_CPU_3_halt_jam : ∀ (ms : MicroState) (v : UInt8), ms.cpu.halted = false →
    ms.pos.toNat ≤ (uops ms.op).size → (ms.complete v).cpu.halted = true →
      (decode ms.op).instr = .JAM := by
  intro ms v hh hle hc
  by_cases hp : ms.pos = 0
  · exfalso
    unfold MicroState.complete at hc
    simp only [hp, beq_self_eq_true, ↓reduceIte] at hc
    split at hc
    · split at hc <;> simp_all
    · split at hc
      · simp_all
      · simp_all
  · rw [dh_complete_mid_cpu ms v hp] at hc
    have hj : ms.curOp = .jamHalt := by
      by_cases hu : ms.curOp = .jamHalt
      · exact hu
      · rw [lat_exec_halted ms _ v hu, hh] at hc; exact absurd hc (by decide)
    rw [← T_CPU_3_halt_uop]
    have hpos : 1 ≤ ms.pos.toNat := by
      have : ms.pos.toNat ≠ 0 := fun h0 => hp (UInt8.toNat_inj.mp (by simpa using h0))
      omega
    have hlt : ms.pos.toNat - 1 < (uops ms.op).size := by omega
    unfold MicroState.curOp at hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hj
    simp only [Option.getD_some] at hj
    rw [← hj]
    exact Array.getElem_mem_toList hlt

/-- A cycle that runs `jamHalt` halts the processor. -/
theorem T_CPU_3_halt_does : ∀ (ms : MicroState) (v : UInt8),
    ms.pos ≠ 0 → ms.curOp = .jamHalt → (ms.complete v).cpu.halted = true := by
  intro ms v hp hu
  rw [dh_complete_mid_cpu ms v hp, hu]
  simp only [MicroState.exec]

end Nes.Cpu.Proofs.DecodeHalt
