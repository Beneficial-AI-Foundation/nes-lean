import Lean
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Processor
import Test.Harte

/-!
# The 31 reference cases of `recorded_processor_tests_pass` against the upstream files

The PRIMARY spec `NesSpec.recorded_processor_tests_pass` conjoins 31 parts, each of the form
`HarteCase.Holds { init, initRam, final, finalRam, cycles }`, whose docstring cites one
SingleStepTests record: ``Case `"<name>"`, `nes6502/v1/<op>.json`.`` This suite checks that each
embedded case is a faithful copy of the record it cites, so the spec's proof is about the
upstream data and not about a mistyped copy (review finding C4).

The cases are not retyped here. `reference_cases%` reads them at compile time from the spec
itself: the parts are the conjuncts of the PRIMARY spec's definition, each part's value is
`HarteCase.Holds c`, and `c`, the cited name and the cited file come from that part's value
and docstring. A change to the spec is therefore checked against the upstream files without
editing this file.

The cited record is the first record of its file, except for a case whose docstring says
"taken across a page": that one is the first record of its file in which the branch is taken
and its target is on another page than the next instruction (computed from the record's
initial registers and memory). Either way the record's `name` must equal the cited name.

Compared, field by field: the initial registers (`pc`, `s`, `a`, `x`, `y`, `p`) and the initial
RAM list (same cells, same order); the final registers and the final RAM list; the cycle count
against the length of the record's bus trace. Upstream records have no `halted` flag: the
initial `halted` must be `false`, and the final `halted` must be `true` exactly when the
record's opcode is one of the twelve JAM opcodes ($02 $12 $22 $32 $42 $52 $62 $72 $92 $B2 $D2
$F2).

If the test data is absent the suite is skipped, as `Test.Harte.runFast` is; a missing cited
file, a missing cited record or any mismatch is a failure.
-/

namespace Test.ReferenceCases

open Lean Elab Term Meta
open Nes.Cpu Nes.Cpu.Proofs

/-- One embedded case with its citation. -/
structure RefCase where
  /-- The part's name, e.g. `T_CPU_8_a9_lda_imm`. -/
  part : String
  /-- The cited record name, e.g. `a9 c3 7a`. -/
  cited : String
  /-- The cited file, relative to `nes6502/v1/`, e.g. `a9.json`. -/
  file : String
  /-- Whether the docstring cites the first taken, page-crossing record. -/
  takenAcrossPage : Bool
  /-- The case as the spec states it. -/
  case : HarteCase

/-- The constants of a right-nested `∧` chain. -/
private partial def conjunctNames (e : Expr) : MetaM (List Name) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← conjunctNames e.appFn!.appArg!) ++ (← conjunctNames e.appArg!)
  match e with
  | .const n _ => return [n]
  | _ => throwError "reference_cases%: conjunct is not a constant: {e}"

/-- The text between the first `pre` and the next `post` after it. -/
private def between (s pre post : String) : Option String :=
  match s.splitOn pre with
  | _ :: rest :: _ =>
    match rest.splitOn post with
    | inner :: _ :: _ => some inner
    | _ => none
  | _ => none

/-- The list of the PRIMARY spec's 31 embedded cases, read from the spec at compile time. -/
elab "reference_cases%" : term => do
  let env ← getEnv
  let primary := ``NesSpec.recorded_processor_tests_pass
  let some ci := env.find? primary | throwError "reference_cases%: {primary} not found"
  let some v := ci.value? | throwError "reference_cases%: {primary} has no value"
  let parts ← conjunctNames v
  let mut items : Array Expr := #[]
  for p in parts do
    let some pci := env.find? p | throwError "reference_cases%: {p} not found"
    let some pv := pci.value? | throwError "reference_cases%: {p} has no value"
    let pv := pv.consumeMData
    unless pv.isAppOfArity ``HarteCase.Holds 1 do
      throwError "reference_cases%: {p} is not `HarteCase.Holds _`"
    let c := pv.appArg!
    let some doc ← findDocString? env p | throwError "reference_cases%: {p} has no docstring"
    let some cited := between doc "Case `\"" "\"`" |
      throwError "reference_cases%: {p}: no cited case name in the docstring"
    let some file := between doc "`nes6502/v1/" "`" |
      throwError "reference_cases%: {p}: no cited file in the docstring"
    let taken : Bool := (doc.splitOn "taken across a page").length != 1
    items := items.push (mkAppN (mkConst ``RefCase.mk)
      #[toExpr (p.componentsRev.head!.toString), toExpr cited, toExpr file, toExpr taken, c])
  return ← mkListLit (mkConst ``RefCase) items.toList

/-- The embedded cases, in the order the PRIMARY spec conjoins them. -/
def cases : List RefCase := reference_cases%

/-! ## Selecting the cited record -/

private def ramAt (s : Test.Harte.Snapshot) (a : UInt16) : Option UInt8 :=
  (s.ram.find? (·.1 == a)).map (·.2)

/-- For a conditional branch opcode, whether its condition holds under status `p`. -/
private def branchTaken (op p : UInt8) : Option Bool :=
  let bit (n : UInt8) := (p >>> n) &&& 1 == 1
  match op with
  | 0x10 => some !(bit 7) | 0x30 => some (bit 7)  -- BPL, BMI
  | 0x50 => some !(bit 6) | 0x70 => some (bit 6)  -- BVC, BVS
  | 0x90 => some !(bit 0) | 0xB0 => some (bit 0)  -- BCC, BCS
  | 0xD0 => some !(bit 1) | 0xF0 => some (bit 1)  -- BNE, BEQ
  | _ => none

/-- The record's instruction is a conditional branch that is taken to another page than the
next instruction's. -/
def takenAcrossPage (c : Test.Harte.Case) : Bool :=
  let i := c.initial
  match ramAt i i.regs.pc, ramAt i (i.regs.pc + 1) with
  | some op, some off =>
    match branchTaken op i.regs.p with
    | some true =>
      let next := i.regs.pc + 2
      let target := next + (if off < 0x80 then off.toUInt16 else off.toUInt16 - 0x100)
      next >>> 8 != target >>> 8
    | _ => false
  | _, _ => false

/-- The twelve JAM opcodes, which stop the 6502. -/
def jamOpcodes : List UInt8 :=
  [0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2]

/-! ## Comparison -/

private def hex (n w : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (w - d.length) '0' ++ d)

private def showRam (l : List (UInt16 × UInt8)) : String :=
  "[" ++ ", ".intercalate (l.map fun (a, v) => s!"{hex a.toNat 4}:{hex v.toNat 2}") ++ "]"

/-- Differences between the embedded registers `s` and the record's registers `r`. -/
private def regDiffs (what : String) (s : Nes.Cpu.State) (r : Test.Harte.CpuRegs) : List String :=
  [("pc", s.pc.toNat, r.pc.toNat, 4), ("s", s.sp.toNat, r.s.toNat, 2),
   ("a", s.a.toNat, r.a.toNat, 2), ("x", s.x.toNat, r.x.toNat, 2),
   ("y", s.y.toNat, r.y.toNat, 2), ("p", s.p.toNat, r.p.toNat, 2)].filterMap
    fun (n, got, want, w) =>
      if got == want then none else some s!"{what}.{n}={hex got w} upstream {hex want w}"

/-- Every difference between the embedded case and the record. -/
def diffs (rc : RefCase) (upstream : Test.Harte.Case) : List String :=
  let c := rc.case
  let opcode := ramAt upstream.initial upstream.initial.regs.pc
  let jam := opcode.any (jamOpcodes.contains ·)
  (if upstream.name == rc.cited then [] else [s!"record name '{upstream.name}'"])
  ++ regDiffs "init" c.init upstream.initial.regs
  ++ (if c.init.halted then ["init.halted=true, upstream records start running"] else [])
  ++ (if c.initRam == upstream.initial.ram.toList then []
      else [s!"initRam {showRam c.initRam} upstream {showRam upstream.initial.ram.toList}"])
  ++ regDiffs "final" c.final upstream.final.regs
  ++ (if c.final.halted == jam then []
      else [s!"final.halted={c.final.halted}, upstream opcode {opcode.map (hex ·.toNat 2)} JAM={jam}"])
  ++ (if c.finalRam == upstream.final.ram.toList then []
      else [s!"finalRam {showRam c.finalRam} upstream {showRam upstream.final.ram.toList}"])
  ++ (if c.cycles == upstream.cycles.size then []
      else [s!"cycles={c.cycles} upstream {upstream.cycles.size}"])

/-- Compare every embedded case with its cited record; one line per case. Returns the number
of failing cases. Skipped (0) when the test data is absent. `cs` is the spec's cases; another
list is passed only to show that the suite catches a corrupted case. -/
def run (cs : List RefCase := cases) : IO UInt32 := do
  let dir := Test.Harte.dataDir
  unless ← dir.isDir do
    IO.println s!"reference cases: {dir} absent (run SRC/scripts/fetch-testdata.sh); skipped"
    return 0
  let mut fails : UInt32 := 0
  for rc in cs do
    let path := dir / rc.file
    unless ← path.pathExists do
      IO.println s!"reference {rc.part}: {rc.file} missing"
      fails := fails + 1
      continue
    let recs ← Test.Harte.loadFile path
    let pick := if rc.takenAcrossPage then recs.findIdx? takenAcrossPage else
      if recs.isEmpty then none else some 0
    let some i := pick |
      IO.println s!"reference {rc.part}: {rc.file} has no cited record"
      fails := fails + 1
      continue
    let upstream := recs[i]!
    let ds := diffs rc upstream
    let which := if rc.takenAcrossPage then s!"record {i} (first taken across a page)"
      else s!"record {i}"
    if ds.isEmpty then
      IO.println s!"reference {rc.part}: {rc.file} {which} \"{upstream.name}\" matches"
    else
      fails := fails + 1
      IO.println s!"reference {rc.part}: {rc.file} {which} \"{upstream.name}\" MISMATCH"
      for d in ds do IO.println s!"  {d}"
  IO.println s!"reference cases: {cs.length - fails.toNat}/{cs.length} match upstream"
  unless cs.length == 31 do
    IO.println s!"reference cases: expected 31 cases, the spec has {cs.length}"
    fails := fails + 1
  return fails

end Test.ReferenceCases
