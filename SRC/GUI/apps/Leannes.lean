import GUI.Win

/-! Entry point of `leannes`, LeanNES on Linux (X11) and on Windows. The program is `GUI.Main`;
`GUI.Measure` adds the options that measure it, and `GUI.Win` the window of Windows. -/

/-- LeanNES: the window, or what an option asks for. -/
def main (args : List String) : IO UInt32 :=
  if System.Platform.isWindows then GUI.Win.main args else GUI.Measure.main args
