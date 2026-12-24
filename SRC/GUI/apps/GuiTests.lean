import GUITest.Registry

/-! Entry point of `gui-tests`. The tests are listed in `GUITest.registry`. -/

/-- Run every registered test, or only the tests named in `args`. Exit code 0 when all pass. -/
def main (args : List String) : IO UInt32 := GUITest.run GUITest.registry args
