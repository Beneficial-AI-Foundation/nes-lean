# Privacy

**Proved here:** nothing yet. This folder has no specs.

**Open obligations (wanted, not proved):**

- *The emulator sends nothing over the network.* Not proved. The emulator core (`SRC/LEAN/CODE/Nes`)
  is a pure state machine with no `IO` (a repository rule, checked by review, not by a proof), but
  the command-line program (`CODE/Main.lean`) and the players (`CODE/Play*`, `CODE/Play/*.c`) are
  ordinary `IO` and C code, and no spec states what they may do.
- *Nothing is written to a file unless the user asks for it.* Not proved. `nes run` writes the
  frames, hashes and audio the user names on the command line; that this is the only output is
  not stated in Lean.
- *A save state contains only the console state.* Partly covered by Correctness/SaveStates (the
  save file round-trips to exactly the console state), but no spec says the file holds nothing else
  about the user.
