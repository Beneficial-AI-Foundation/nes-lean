nes-lean (macOS, Apple silicon): a formally verified NES emulator written in Lean 4.

  bin/nes      the headless emulator. It needs no libraries beyond the system ones.

    bin/nes run <rom.nes>     run a ROM without a window: PNG/PPM frames, frame hashes,
                              WAV audio, scripted controller input
    bin/nes --help            every option
    bin/nes --version         the version of this program

Test ROMs: blargg's instr_test-v5/all_instrs.nes stops at test 3, "AB ATX #n". This is
deliberate. Real chips do not agree on that unofficial opcode ($AB, ATX/LXA immediate), and the
emulator follows the SingleStepTests reference for it (A and X := (A | $EE) & operand), where
blargg's test expects A and X := operand. The official instructions are not affected.

No game ROMs are included. Use ROMs you have the right to use, for example homebrew games
published by their authors.

The live window with keyboard and sound (nes-play, which needs SDL3) is not part of this
download; build it from source (README.md, "Play"), or use the browser player.

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC).
