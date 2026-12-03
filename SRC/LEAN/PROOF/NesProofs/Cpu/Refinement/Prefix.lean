import PROOF.NesProofs.Cpu.Refinement.Core
import SPEC.NesSpec.Model.Cpu.Refinement.Prefix

/-!
# `Nes.Cpu.Proofs.Refinement.Prefix` — T-REF-1: the 13 addressing-mode prefixes

## Spec

`PrefixSpec mode`: let `ms` be the machine right after the opcode fetch of an instruction that
starts in state `s` (`PreCtx`: `pos = 1`, `cpu = s` with `PC + 1`, `crossed = false`), whose
program is `modePrefix mode ++ rest` with `rest` non-empty and not starting with a conditional
micro-op. Then there are latch values `base`, `data` such that, for any fuel `f`,
`runInstr (f + k) ms m = bump k (runInstr f ms' m)` where
* `k = prefixCycles mode pageCross crossed` = number of prefix micro-ops, minus one when the
  `indexFixup` of `absx/absy/indy` is skipped (read opcode, no page cross);
* `ms'` is `ms` with `PC` advanced by the operand bytes (`prefixPcInc`), `pos` pointing at the
  first micro-op of `rest`, `addr`/`crossed` = `Isa.resolve s m mode` for the modes that resolve
  an address (`ind`: the pointer `m.read16 (s.pc + 1)`, see `prefixAddr`), unchanged for
  `imp/acc/imm/rel` (whose operand, if any, is fetched by the suffix);
* the memory passed on is `m` itself: prefixes perform no writes;
* for the indexed modes `base = addr - index` (the un-indexed base, used by `SHY/SHX/AHX/TAS`).

`prefix_<mode>` proves `PrefixSpec` for each of the 13 modes; `prefix_spec` collects them.
Method: symbolic execution of `runInstr` cycle by cycle (`cyc`, `cyc_skip`), with a case
split on the page-cross condition for the three fixup modes.
-/

set_option linter.unusedSimpArgs false

namespace Nes.Cpu.Proofs.Refinement
open Nes Nes.Cpu MicroState

/-! ## Addressing prefixes -/









set_option hygiene false in
/-- Open a `PrefixSpec` goal: destructure the context, pick the `base`/`data` witnesses. -/
macro "prefix_intro" b:term:max d:term:max : tactic => `(tactic| (
  intro s m ms rest f ⟨hpos, hcpu, hcr, hu, hr, hc⟩
  have hc' := fun ms => skips_of_not_isCond ms _ hc
  rw [Array.getD_eq_getD_getElem?] at hc'
  simp only [modePrefix] at hu
  refine ⟨$b, $d, ?_, by simp [hasFixup, resolvesAddr, prefixAddr, resolve, absIndexed, zpPtr,
    indexReg, Mem.read16, UInt16.add_assoc]⟩
  simp only [resolvesAddr, prefixCycles, hasFixup, prefixAddr, modePrefix, prefixPcInc,
    List.size_toArray, List.length_cons, List.length_nil, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Nat.sub_zero, ite_true, Nat.reduceAdd]))

theorem mod256_mod256 (x : UInt16) : x % 256 % 256 = x % 256 := by
  apply UInt16.toNat_inj.mp; simp [UInt16.toNat_mod]

/-- Close the final equation between the computed and the spec'd post-prefix machine. -/
macro "prefix_close" : tactic => `(tactic| (
  simp [bump, resolve, zpIndexed, absIndexed, zpPtr, Mem.read16, UInt16.add_assoc, UInt16.lo, mod256_mod256, *]))

theorem prefix_imp : PrefixSpec .imp := by
  prefix_intro ms.base ms.data
  cases ms; simp_all [bump]

theorem prefix_zp : PrefixSpec .zp := by
  prefix_intro ms.base ms.data
  cyc
  prefix_close

theorem prefix_zpx : PrefixSpec .zpx := by
  prefix_intro ms.base ms.data
  rw [show f + 2 = f + 1 + 1 from rfl]
  cyc; cyc
  prefix_close

theorem prefix_zpy : PrefixSpec .zpy := by
  prefix_intro ms.base ms.data
  rw [show f + 2 = f + 1 + 1 from rfl]
  cyc; cyc
  prefix_close

theorem prefix_abs : PrefixSpec .abs := by
  prefix_intro ms.base (m.read (s.pc + 1))
  rw [show f + 2 = f + 1 + 1 from rfl]
  cyc; cyc
  prefix_close

theorem prefix_ind : PrefixSpec .ind := by
  prefix_intro ms.base (m.read (s.pc + 1))
  rw [show f + 2 = f + 1 + 1 from rfl]
  cyc; cyc
  prefix_close

theorem prefix_acc : PrefixSpec .acc := by
  prefix_intro ms.base ms.data
  cases ms; simp_all [bump]

theorem prefix_imm : PrefixSpec .imm := by
  prefix_intro ms.base ms.data
  cases ms; simp_all [bump]

theorem prefix_rel : PrefixSpec .rel := by
  prefix_intro ms.base ms.data
  cases ms; simp_all [bump]

theorem prefix_indx : PrefixSpec .indx := by
  prefix_intro ms.base (m.read (m.read (s.pc + 1) + s.x).toUInt16)
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl]
  cyc; cyc; cyc; cyc
  prefix_close

theorem prefix_absx : PrefixSpec .absx := by
  prefix_intro (UInt16.ofLoHi (m.read (s.pc + 1)) (m.read (s.pc + 2))) (m.read (s.pc + 1))
  split <;> rename_i hx <;>
    simp [resolve, absIndexed, Mem.read16, UInt16.add_assoc] at hx
  · rw [show f + (3 - 1) = f + 1 + 1 from rfl]
    cyc; cyc_skip
    prefix_close
  · rw [show f + (3 - 0) = f + 1 + 1 + 1 from rfl]
    cyc; cyc; cyc
    prefix_close

theorem prefix_absy : PrefixSpec .absy := by
  prefix_intro (UInt16.ofLoHi (m.read (s.pc + 1)) (m.read (s.pc + 2))) (m.read (s.pc + 1))
  split <;> rename_i hx <;>
    simp [resolve, absIndexed, Mem.read16, UInt16.add_assoc] at hx
  · rw [show f + (3 - 1) = f + 1 + 1 from rfl]
    cyc; cyc_skip
    prefix_close
  · rw [show f + (3 - 0) = f + 1 + 1 + 1 from rfl]
    cyc; cyc; cyc
    prefix_close

theorem prefix_indy : PrefixSpec .indy := by
  prefix_intro (zpPtr m (m.read (s.pc + 1))) (m.read (m.read (s.pc + 1)).toUInt16)
  split <;> rename_i hx <;>
    simp [resolve, absIndexed, zpPtr, UInt16.add_assoc] at hx
  · rw [show f + (4 - 1) = f + 1 + 1 + 1 from rfl]
    cyc; cyc; cyc_skip
    prefix_close
  · rw [show f + (4 - 0) = f + 1 + 1 + 1 + 1 from rfl]
    cyc; cyc; cyc; cyc
    prefix_close


theorem prefix_spec : ∀ mode, PrefixSpec mode
  | .imp => prefix_imp | .acc => prefix_acc | .imm => prefix_imm | .rel => prefix_rel
  | .zp => prefix_zp | .zpx => prefix_zpx | .zpy => prefix_zpy | .abs => prefix_abs
  | .absx => prefix_absx | .absy => prefix_absy | .ind => prefix_ind | .indx => prefix_indx
  | .indy => prefix_indy

end Nes.Cpu.Proofs.Refinement
