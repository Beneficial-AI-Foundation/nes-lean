nes-lean for Linux (x86_64)
===========================

An NES emulator written in Lean 4. The emulator is a pure state machine; its CPU, picture
and audio units come with machine-checked theorems relating the cycle-level implementation
to specifications (see the repository's PLAN.md and audit notes for the exact statements
and their assumptions). No ROMs are included.
Source: https://github.com/Beneficial-AI-Foundation/nes-lean

Run
  ./nes-play [ROM.nes]       live window with sound; keyboard as controller 1. Without a ROM,
                             drop a .nes file onto the window. --scale N sets the size.
  bin/nes run ROM.nes        headless: PNG/PPM frames, frame hashes, WAV audio, scripted
                             input; bin/nes --help lists the options

Keys: arrows = D-pad, X = A, Z = B, Enter = Start, Right Shift / Tab = Select, P = pause,
R = reset, Esc = quit.

Contents
  nes-play       launcher: points bin/nes-play at the bundled SDL3 and starts it
  bin/nes        the headless emulator
  bin/nes-play   the live player
  lib/           SDL3 3.4.20 (shared library), built from source for X11 with ALSA and
                 PulseAudio sound
  LICENSE        nes-lean; LICENSE-SDL3.txt for SDL3 (zlib licence)

Requirements
  glibc and an X11 display (Wayland desktops: through XWayland). Sound through PulseAudio
  (or PipeWire's PulseAudio service) or ALSA.

Checking this download
  This archive was built and signed by VeriLib from the tagged commit, twice, with the same
  bytes both times. The release's verify page on VeriApps lists the commands to check the
  signature and checksum, and to rebuild it yourself.
