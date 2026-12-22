/*
 * The sound output of LeanNES (audio.c): one stream of samples to the computer's sound device.
 *
 * The samples are signed 16-bit numbers, low byte first (little-endian), one channel (mono),
 * 44 100 samples per second: the format of the sound that Play.Core makes (nes_core_pcm).
 *
 * Plain C: this header needs no Tcl, Tk or Lean header.
 */
#ifndef NES_AUDIO_H
#define NES_AUDIO_H

#include <stddef.h>
#include <stdint.h>

/* Opens the sound device: Core Audio on macOS, winmm.dll on Windows, ALSA (libasound.so.2) on Linux.
 * Answers 1 when a device is ready and 0 when there is none (or no winmm.dll, no libasound.so.2):
 * the program then runs silently. Call it once. Call the two functions below only after it has
 * answered 1: they do not check. */
int nes_audio_open(void);

/* Gives samples to the device: `length` bytes at `bytes`, two bytes a sample, in the format above.
 * At most about 100 ms of sound waits to be played; what is more than that is dropped. */
void nes_audio_push(const uint8_t *bytes, size_t length);

/* Forgets the samples that are waiting to be played (a pause, a new game, sound turned off). */
void nes_audio_clear(void);

#endif
