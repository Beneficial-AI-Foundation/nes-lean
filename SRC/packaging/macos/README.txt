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

No game ROMs are included. Use ROMs you have the right to use. These NES homebrew games are
free software, released by their authors with their source code:

  nes15 (Mathew Brenaman), the Fifteen Puzzle. BSD-style licence (the game's LICENSE file).
    https://github.com/christopherpow/nes-test-roms/tree/95d8f621ae55cee0d09b91519a8989ae0e64753b/nes15-1.0.0
  Thwaite (Damian Yerrick), missile defence. GNU GPL version 3 or later.
    https://github.com/pinobatch/thwaite-nes/releases  (thwaite.nes; also https://pineight.com/nes/)
  Concentration Room (Damian Yerrick), card matching. GNU GPL version 3 or later.
    https://github.com/pinobatch/croom-nes/releases  (croom.nes; also https://pineight.com/nes/)

The live window with keyboard and sound (nes-play, which needs SDL3) is not part of this
download; build it from source (README.md, "Play"), or use the browser player.

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC).
