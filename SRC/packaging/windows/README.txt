nes-lean (Windows x86_64): a formally verified NES emulator written in Lean 4.

  bin\nes.exe  the headless emulator. It needs no libraries beyond those of Windows 10
               (version 1903) or later.

    bin\nes.exe run <rom.nes>  run a ROM without a window: PNG/PPM frames, frame hashes,
                               WAV audio, scripted controller input
    bin\nes.exe --help         every option
    bin\nes.exe --version      the version of this program

It is a command-line program: run it from PowerShell or Command Prompt. It is not signed with
an Authenticode certificate.

Test ROMs: blargg's instr_test-v5/all_instrs.nes stops at test 3, "AB ATX #n". This is
deliberate. Real chips do not agree on that unofficial opcode ($AB, ATX/LXA immediate), and the
emulator follows the SingleStepTests reference for it (A and X := (A | $EE) & operand), where
blargg's test expects A and X := operand. The official instructions are not affected.

No game ROMs are included. Use ROMs you have the right to use, for example homebrew games
published by their authors.

The live window with keyboard and sound (nes-play, which needs SDL3) is not part of this
download on any system; use the browser player (README.md, "In the browser").

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC).
