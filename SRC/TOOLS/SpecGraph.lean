import Lean
open Lean

/-!
# Spec dependency graph

Run from `SRC/LEAN` (after `lake build`):

    lake env lean --run ../TOOLS/SpecGraph.lean > SPEC/dependencies.json
    python3 ../TOOLS/spec_graph_md.py SPEC/dependencies.json > SPEC/DEPENDENCIES.md

A spec is a `def NesSpec.<name> : Prop`; its proof is the theorem whose type is that constant
(`NesProofs.<name>`). There is an edge `A → B` when the proof of A uses the proof of B, directly or
through helper lemmas that are not themselves spec proofs. The graph is read from the elaborated
proof terms (`getUsedConstants`), not from the source text.

Most spec proofs restate a theorem that already existed in the proof library, e.g.
`theorem NesProofs.T_REF_3_roundtrip : NesSpec.T_REF_3_roundtrip := @Nes.System.Proofs.SaveState.T_REF_3_roundtrip`,
and the other proofs use that original theorem, not the restatement. So the theorem a spec proof
wraps counts as the proof of that spec too (`wrapped`).
-/

/-- Root module of the proofs, the spec namespace, and the namespaces that belong to this project. -/
def proofRoot : Name := `PROOF.NesProofs
def specNs : Name := `NesSpec
def ourRoots : List Name := [`NesSpec, `NesProofs, `Nes]

def ours (n : Name) : Bool := ourRoots.any (·.isPrefixOf n)

/-- spec name ↦ proof name: theorems whose type is a spec constant `NesSpec.x`. -/
def specProofs (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && ours n then m := m.insert s n
  return m

/-- The theorem of ours that the proof `p` merely restates (its value is that theorem, possibly
under lambdas and applied to the bound variables), if any. -/
def wrapped (env : Environment) (p : Name) : Option Name := do
  let .thmInfo t ← env.find? p | none
  let mut v := t.value
  while v.isLambda do v := v.bindingBody!
  let .const c _ := v.getAppFn | none
  let .thmInfo _ ← env.find? c | none
  if ours c && c != p then some c else none

/-- The specs whose proofs a proof uses, looking through helpers that are not spec proofs. -/
partial def usedSpecs (env : Environment) (specOf : Std.HashMap Name Name) (self : Name)
    (start : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := (env.find? start).map (·.getUsedConstantsAsSet.toList) |>.getD []
  let mut out := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !ours c then continue
    seen := seen.insert c
    if let some s := specOf.get? c then
      if s != self && !out.contains s then out := out.push s   -- another spec's proof: an edge
    else if let some ci := env.find? c then
      todo := ci.getUsedConstantsAsSet.toList ++ todo   -- a helper: look inside
  return out

def jsonList (xs : List Name) : String :=
  "[" ++ ", ".intercalate (xs.map fun x => s!"\"{x}\"") ++ "]"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let proofOf := specProofs env
  -- every theorem that proves a spec: its NesProofs restatement and the theorem it wraps
  let mut specOf : Std.HashMap Name Name := {}
  for (s, p) in proofOf.toList do
    specOf := specOf.insert p s
    if let some w := wrapped env p then specOf := specOf.insert w s
  let specs := proofOf.toList.map (·.1) |>.toArray.qsort (·.toString < ·.toString)
  let mut uses : Std.HashMap Name (Array Name) := {}
  for s in specs do
    let p := proofOf.get! s
    let start := (wrapped env p).getD p
    uses := uses.insert s ((usedSpecs env specOf s start).qsort (·.toString < ·.toString))
  let mut lines := #[]
  for s in specs do
    let u := uses.getD s #[]
    let by_ := specs.filter fun t => (uses.getD t #[]).contains s
    let kind := if by_.isEmpty then "PRIMARY" else "SECONDARY"
    lines := lines.push
      s!"  \"{s}\": \{\"proof\": \"{proofOf.get! s}\", \"kind\": \"{kind}\", \"uses\": {jsonList u.toList}, \"usedBy\": {jsonList by_.toList}}"
  IO.println ("{\n" ++ ",\n".intercalate lines.toList ++ "\n}")
