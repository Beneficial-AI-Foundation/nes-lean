import CODE.Nes.Cpu.Decode
import SPEC.NesSpec.Model.Cpu.Decode

/-!
# `Nes.Cpu.Proofs.Decode` — T-CPU-3 (decoder structure) and T-CPU-4 (cycle table)

## Spec

* **T-CPU-3 (totality).** `decode` is total by construction: `table` is a
  `Vector Entry 256` indexed by `op.toNat < 256`, so every byte decodes, and
  `decode op = decodeFin ⟨op.toNat, _⟩` for every `op : UInt8` (`T_CPU_3_total`).
* **T-CPU-3 (JAM set).** For every opcode `i : Fin 256`, the entry is `JAM` iff `i` is one of
  the 12 bytes of `jamOpcodes` (`$02 $12 $22 $32 $42 $52 $62 $72 $92 $B2 $D2 $F2`), and those
  12 bytes are pairwise distinct (`T_CPU_3_jam`).
* **T-CPU-3 (`aaabbbcc` structure).** `structDecode` is an independent decoder written from the
  6502 bit layout `aaa bbb cc` (`cc = op &&& 3`, `aaa = op >>> 5`, `bbb = (op >>> 2) &&& 7`).
  On every official opcode the table agrees with it: `structDecode op = some (instr, mode)`
  (`T_CPU_3_struct`). Moreover `structDecode` covers *exactly* the official opcodes:
  `(structDecode op).isSome ↔ official` (`T_CPU_3_struct_exact`).
* **T-CPU-4 (base cycles).** For all 256 opcodes, `cycles = cycleFormula instr mode`, where
  `cycleFormula` is a structural formula by instruction class (`control`, `branch`, `read`,
  `store`, `rmw`) and addressing mode (`T_CPU_4_cycles`). No per-opcode exceptions are needed.
* **T-CPU-4 (page cross).** For all 256 opcodes, `pageCross = true` iff the instruction is in
  the explicit read list `pageCrossReads` (`ADC AND CMP EOR LDA LDX LDY ORA SBC LAX LAS NOP`)
  and the mode is `absx`, `absy` or `indy` (`T_CPU_4_pageCross`). In particular the unstable
  `AHX SHY SHX TAS` (stores) and `XAA` (immediate only) never take the penalty, and `LAS`
  (only `$BB`, absy) does.
-/

namespace Nes.Cpu.Proofs

open Nes.Cpu

/-! ### T-CPU-3: totality and JAM set -/

/-- `decode` is total by construction and agrees with `decodeFin`. -/
theorem T_CPU_3_total (op : UInt8) : decode op = decodeFin ⟨op.toNat, UInt8.toNat_lt op⟩ := rfl

/-- `JAM` decodes from exactly the 12 bytes of `jamOpcodes`, which are distinct. -/
theorem T_CPU_3_jam :
    jamOpcodes.Nodup ∧ jamOpcodes.length = 12 ∧
    ∀ i : Fin 256, (decodeFin i).instr = .JAM ↔ i.val ∈ jamOpcodes.map UInt8.toNat := by
  decide +kernel

/-! ### T-CPU-3: the `aaabbbcc` structural decoder -/





/-- On official opcodes the table agrees with the `aaabbbcc` structural decoder. -/
theorem T_CPU_3_struct : ∀ op : Fin 256, (decodeFin op).official = true →
    structDecode (UInt8.ofNat op.val) = some ((decodeFin op).instr, (decodeFin op).mode) := by
  decide +kernel

/-- The structural decoder covers exactly the 151 official opcodes. -/
theorem T_CPU_3_struct_exact : ∀ op : Fin 256,
    (structDecode (UInt8.ofNat op.val)).isSome = (decodeFin op).official := by
  decide +kernel

/-! ### T-CPU-4: cycle table -/





/-- The table's base cycles equal the structural formula, for all 256 opcodes. -/
theorem T_CPU_4_cycles : ∀ op : Fin 256,
    (decodeFin op).cycles.toNat = cycleFormula (decodeFin op).instr (decodeFin op).mode := by
  decide +kernel


/-- The page-cross penalty applies to exactly the reads in `pageCrossReads` with an
indexed mode `absx`/`absy`/`indy`. -/
theorem T_CPU_4_pageCross : ∀ op : Fin 256,
    (decodeFin op).pageCross = true ↔
      ((decodeFin op).instr ∈ pageCrossReads ∧
        (decodeFin op).mode ∈ [AddrMode.absx, .absy, .indy]) := by
  decide +kernel

end Nes.Cpu.Proofs
