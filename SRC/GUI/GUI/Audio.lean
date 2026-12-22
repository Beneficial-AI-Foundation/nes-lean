/-!
# `GUI.Audio`: the sound output

lean-gtk has no sound, so the sound of LeanNES stays in C: `SRC/NATIVE/audio.c`, the file the
Tcl/Tk app links too (Core Audio on macOS, ALSA found at run time on Linux). This module is its
Lean interface: open the device, give it samples, forget the samples that wait.

## The samples

Signed 16-bit numbers, low byte first, one channel, 44 100 samples a second: the format of the
sound that `Play.Core` makes. The device keeps at most about 100 ms of sound waiting to be
played and drops what is more, so samples are pushed as they are made, a frame at a time, and
not seconds ahead.

## The ready flag

`audio.c` wants its `open` called once and its other two functions called only after `open`
answered that a device is ready. A caller of this module does not have to care: the flag that
says so is kept in C, in `SRC/GUI/c/gui_audio.c`, next to the device it guards. The device is one
per program (it is a `static` of `audio.c`), so its flag is one per program as well; and that C
file is the only way from Lean to `audio.c`, so no Lean code can go round the check. A lock
there makes the check and the call one step: the functions below may be called from any thread,
at any time, in any order.

## Running without compiling

The four functions exist only in a compiled program that links the two C objects, which
`lakefile.lean` attaches to the `GUI` library. Lean's interpreter (`#eval`, `lean --run`) cannot
call them: it stops with "Could not find native implementation of external declaration".
-/

namespace GUI.Audio

/-- How many samples the device plays each second. -/
def sampleRate : Nat := 44100

/-- How many bytes one sample is: 16 bits, the low byte first. -/
def bytesPerSample : Nat := 2

/-- Open the computer's sound device. Returns `true` when a device is ready, and `false` when
there is none: the program then goes on silently, and `push` and `clear` do nothing.
Only the first call opens anything; every later call returns the first call's answer. -/
@[extern "gui_audio_open"]
opaque openDevice : IO Bool

/-- Whether `openDevice` has been called and found a device. It never opens one itself. -/
@[extern "gui_audio_ready"]
opaque ready : IO Bool

/-- Give `samples` to the device, in the format above (`bytesPerSample` bytes a sample). The
array is only read, and only during the call. What does not fit in the 100 ms that may wait is
dropped. An odd last byte is left out, and an array of fewer than two bytes is nothing to play.
Without a ready device (before `openDevice`, or after it returned `false`) this does nothing. -/
@[extern "gui_audio_push"]
opaque push (samples : @& ByteArray) : IO Unit

/-- Forget the samples that wait to be played: for a pause, a reset, a new game, sound turned
off. Without a ready device this does nothing. -/
@[extern "gui_audio_clear"]
opaque clear : IO Unit

end GUI.Audio
