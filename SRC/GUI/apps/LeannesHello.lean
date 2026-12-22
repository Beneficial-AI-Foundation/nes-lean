import GUI.Hello

/-! Entry point of `leannes-hello`. The program is `GUI.Hello`. -/

/-- Show the test picture in a window. -/
def main (args : List String) : IO UInt32 := GUI.Hello.main args
