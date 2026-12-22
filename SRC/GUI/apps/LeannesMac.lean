import GUI.MacRun

/-! Entry point of `leannes-mac`, LeanNES in a native Mac window. The program is `GUI.MacRun`. -/

/-- LeanNES: the window, or what an option asks for. -/
def main (args : List String) : IO UInt32 := GUI.MacRun.main args
