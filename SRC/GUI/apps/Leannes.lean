import GUI.Measure

/-! Entry point of `leannes`. The program is `GUI.Main`; `GUI.Measure` adds the options that
measure it. -/

/-- LeanNES: the window, or what an option asks for. -/
def main (args : List String) : IO UInt32 := GUI.Measure.main args
