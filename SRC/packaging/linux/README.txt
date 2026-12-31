LeanNES (Linux x86_64): a NES emulator written in Lean 4, with proofs about the console it emulates.

  bin/leannes    the app: opens a window. From the .deb: LeanNES in the menu, or the command leannes.
                 bin/leannes <game.nes> opens that game at once.
  bin/nes        the command-line emulator, without a window
  share/         the menu entry, the icon and the licences

Needs X11 (or Xwayland); the fonts are in the program. Sound needs PulseAudio, or PipeWire with
pipewire-pulse, which most desktops have; without it the games run silently.

Keys: arrow keys = control pad, X = A, Z = B, Enter = Start, Tab or right Shift = Select,
P = pause, R = reset. The Game menu also pauses, resets and turns the sound off; the View menu
changes the size of the picture.

Open Game shows your desktop's file dialog if zenity or kdialog is installed, as most desktops have
one of them; otherwise a simple dialog of its own. A game file can also be dropped on the window.

No game is included. Open a game file that you have the right to use. These NES homebrew games are
free software, released by their authors with their source code (the start screen links them):

  nes15 (Mathew Brenaman), the Fifteen Puzzle. BSD-style licence (the game's LICENSE file).
    https://github.com/christopherpow/nes-test-roms/tree/95d8f621ae55cee0d09b91519a8989ae0e64753b/nes15-1.0.0
  Thwaite (Damian Yerrick), missile defence. GNU GPL version 3 or later.
    https://github.com/pinobatch/thwaite-nes/releases  (thwaite.nes; also https://pineight.com/nes/)
  Concentration Room (Damian Yerrick), card matching. GNU GPL version 3 or later.
    https://github.com/pinobatch/croom-nes/releases  (croom.nes; also https://pineight.com/nes/)

The command-line emulator nes comes with the app, as bin/nes; the .deb puts it at
/opt/LeanNES/bin/nes and adds no command nes. Give that path in place of nes:
    nes run <game.nes>   run a game without a window: PNG/PPM frames, frame hashes, WAV audio,
                         scripted controller input
    nes --help           every option

Test ROMs: blargg's instr_test-v5/all_instrs.nes stops at test 3, "AB ATX #n". This is
deliberate. Real chips do not agree on that unofficial opcode ($AB, ATX/LXA immediate), and the
emulator follows the SingleStepTests reference for it (A and X := (A | $EE) & operand), where
blargg's test expects A and X := operand. The official instructions are not affected.

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC). The window, the keyboard and the sound around the
emulator are tested, not proved. The app does not use the network.

NES is a trademark of Nintendo. LeanNES is not made, sponsored or endorsed by Nintendo.
