LeanNES (macOS 14 or later, Apple silicon): a NES emulator written in Lean 4, with proofs about the
console it emulates.

This is the app with the window made with lean-gtk, a GUI toolkit written in Lean.

Move LeanNES.app to Applications and open it. Open a game file with the button on the start screen,
File > Open Game or Cmd+O, or drop it on the window. A game file cannot be dropped
on the app's icon or opened from the Finder yet.
The command-line emulator is LeanNES.app/Contents/MacOS/nes.

Keys: arrow keys = control pad, X = A, Z = B, Enter = Start, Tab or right Shift = Select,
P = pause, R = reset. The Game menu also pauses, resets and turns the sound off; the View menu
changes the size of the picture. Close the window or press Cmd+Q to quit.

No game is included. Open a game file that you have the right to use. These NES homebrew games are
free software, released by their authors with their source code (the start screen links them):

  nes15 (Mathew Brenaman), the Fifteen Puzzle. BSD-style licence (the game's LICENSE file).
    https://github.com/christopherpow/nes-test-roms/tree/95d8f621ae55cee0d09b91519a8989ae0e64753b/nes15-1.0.0
  Thwaite (Damian Yerrick), missile defence. GNU GPL version 3 or later.
    https://github.com/pinobatch/thwaite-nes/releases  (thwaite.nes; also https://pineight.com/nes/)
  Concentration Room (Damian Yerrick), card matching. GNU GPL version 3 or later.
    https://github.com/pinobatch/croom-nes/releases  (croom.nes; also https://pineight.com/nes/)

The command-line emulator nes comes with the app:
    nes run <game.nes>   run a game without a window: PNG/PPM frames, frame hashes, WAV audio,
                         scripted controller input
    nes --help           every option

Test ROMs: blargg's instr_test-v5/all_instrs.nes stops at test 3, "AB ATX #n". This is
deliberate. Real chips do not agree on that unofficial opcode ($AB, ATX/LXA immediate), and the
emulator follows the SingleStepTests reference for it (A and X := (A | $EE) & operand), where
blargg's test expects A and X := operand. The official instructions are not affected.

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC). The window, the keyboard and the sound around the
emulator are tested, not proved. The app does not use the network; a link that you click is opened
by your browser.

The licences of the parts, lean-gtk, its fonts and tables among them, are in
LeanNES.app/Contents/Resources/Licenses.

NES is a trademark of Nintendo. LeanNES is not made, sponsored or endorsed by Nintendo.
