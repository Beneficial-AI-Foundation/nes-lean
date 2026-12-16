import CODE.Nes.Cpu.Isa
import SPEC.NesSpec.Model.Cpu.Stack

/-! Definitions used to state the specs, moved here from `PROOF.NesProofs.Hoare.Logic`. -/

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- Assertions over CPU state and memory. -/
abbrev Assn := State → Mem → Prop
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- Run `n` instructions; return the final state, memory and total cycles. -/
def steps : Nat → State → Mem → State × Mem × Nat
  | 0, s, m => (s, m, 0)
  | n + 1, s, m =>
    let r := step s m
    let r' := steps n r.1 r.2.1
    (r'.1, r'.2.1, r.2.2 + r'.2.2)
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- `bytes` are stored at `base, base+1, …` (wrapping modulo 2^16). -/
def codeAt (m : Mem) (base : UInt16) : List UInt8 → Prop
  | [] => True
  | b :: bs => m.read base = b ∧ codeAt m (base + 1) bs
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- A set of addresses. -/
abbrev Region := UInt16 → Prop
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- `m'` agrees with `m` outside `F` (everything not in `F` is unchanged). -/
def Agree (F : Region) (m m' : Mem) : Prop := ∀ a, ¬ F a → m'.read a = m.read a
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- The memory assertion `R` reads only cells outside `F`. -/
def Indep (R : Mem → Prop) (F : Region) : Prop := ∀ m m', Agree F m m' → R m → R m'
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- The assertion does not depend on `pc`. -/
def PcFree (P : Assn) : Prop := ∀ s m (pc : UInt16), P s m → P { s with pc := pc } m
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- From every `P`-state, finitely many instructions reach a `Q`-state. -/
def Reach (P Q : Assn) : Prop :=
  ∀ s m, P s m → ∃ n, Q (steps n s m).1 (steps n s m).2.1
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- `{P} entry ⟶ exit {Q}`: total correctness, existential fuel. -/
def Triple (P : Assn) (entry exit : UInt16) (Q : Assn) : Prop :=
  Reach (fun s m => P s m ∧ s.pc = entry) (fun s m => s.pc = exit ∧ Q s m)
end Nes.Hoare

namespace Nes.Hoare
open Nes Nes.Cpu Nes.Cpu.Proofs
/-- `Triple` whose run modifies only the region `F` (final memory agrees with the initial one
outside `F`). -/
def TripleM (P : Assn) (entry exit : UInt16) (Q : Assn) (F : Region) : Prop :=
  ∀ s m, P s m → s.pc = entry →
    ∃ n, (steps n s m).1.pc = exit ∧ Q (steps n s m).1 (steps n s m).2.1 ∧
      Agree F m (steps n s m).2.1
end Nes.Hoare
