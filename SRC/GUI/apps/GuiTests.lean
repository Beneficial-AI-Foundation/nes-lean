import GUITest.Registry

/-! Entry point of `gui-tests`. The tests are listed in `GUITest.registry`. -/

/-- Run every registered test, or only the tests named in `args`. Exit code 0 when all pass.
With `--ownership-probe` alone, be the child process of the test `ownership.sharing`. -/
def main (args : List String) : IO UInt32 :=
  if args == ["--ownership-probe"] then GUITest.Ownership.probe
  else GUITest.run GUITest.registry args
