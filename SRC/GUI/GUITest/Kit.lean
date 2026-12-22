/-!
# The test kit of `gui-tests`

A test is a named `IO` action that throws when it fails. `GUITest/Registry.lean` lists the
tests; `run` runs them and prints one `PASS` or `FAIL` line for each.
-/

namespace GUITest

/-- One test. `run` returns normally when the test passes and throws to fail it. -/
structure Case where
  /-- The name the runner prints, `<area>.<what>`; unique in the registry. -/
  name : String
  /-- The test itself. It must not need a display. -/
  run : IO Unit

/-- Fail the running test, saying `what` was expected, unless `ok` holds. -/
def check (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"expected: {what}")

/-- Take the value of a result, or fail the running test with the error and `what` it was. -/
def get {ε α : Type} [ToString ε] (what : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- Run `cases` in order and print `PASS <name>` or `FAIL <name>: <reason>` for each, then a
summary. With `only` not empty, run just the tests named there. Returns the exit code: 0 when
every test run passed, 1 when one failed, 2 when a name in `only` is not a test. -/
def run (cases : List Case) (only : List String := []) : IO UInt32 := do
  if let some unknown := only.find? fun name => !cases.any (·.name == name) then
    IO.eprintln s!"gui-tests: no test named {unknown}"
    return 2
  let chosen := if only.isEmpty then cases else cases.filter (only.contains ·.name)
  let mut failed := 0
  for c in chosen do
    try
      c.run
      IO.println s!"PASS {c.name}"
    catch e =>
      IO.println s!"FAIL {c.name}: {e}"
      failed := failed + 1
  IO.println s!"gui-tests: {chosen.length} test(s), {failed} failed"
  return if failed == 0 then 0 else 1

end GUITest
