import GUI.Main

/-! Entry point of `leannes`. The program is `GUI.Main`. -/

/-- LeanNES: the window, or what an option asks for. -/
def main (args : List String) : IO UInt32 := GUI.Main.main args
