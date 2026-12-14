nes-lean (macOS, Apple silicon): a formally verified NES emulator written in Lean 4.

  bin/nes      the headless emulator. It needs no libraries beyond the system ones.

    bin/nes run <rom.nes>     run a ROM without a window: PNG/PPM frames, frame hashes,
                              WAV audio, scripted controller input
    bin/nes --help            every option

No game ROMs are included. Use ROMs you have the right to use, for example homebrew games
published by their authors.

The live window with keyboard and sound (nes-play, which needs SDL3) is not part of this
download; build it from source (README.md, "Play"), or use the browser player.

What is proved about the emulator, and what is not, is listed on its VeriLib certificate and in
the repository (specs.csv, SRC/LEAN/SPEC).
