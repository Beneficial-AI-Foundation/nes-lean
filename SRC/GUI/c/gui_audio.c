/*
 * The C side of GUI.Audio (GUI/Audio.lean): the three functions of SRC/NATIVE/audio.h behind the
 * calling convention of compiled Lean.
 *
 *   @[extern "gui_audio_open"]  opaque openDevice : IO Bool
 *   @[extern "gui_audio_ready"] opaque ready : IO Bool
 *   @[extern "gui_audio_push"]  opaque push (samples : @& ByteArray) : IO Unit
 *   @[extern "gui_audio_clear"] opaque clear : IO Unit
 *
 * audio.h asks two things of its caller: nes_audio_open is called once, and nes_audio_push and
 * nes_audio_clear are called only after it has answered 1 (they do not check). In a program of SRC/GUI
 * this file is the only caller, and it keeps both rules itself: `state` records the one call of
 * nes_audio_open and its answer, and the other functions read it before they do anything. So Lean code
 * may call the four functions at any time and in any order.
 *
 * `lock` makes reading `state` and calling audio.c one step. The rules therefore hold as well when
 * Lean tasks on several threads use GUI.Audio, and no two functions of audio.c ever run at the same
 * time (audio.c does not say that they may). The lock is held for a short time only: audio.c drops
 * what the device cannot take now, it does not wait for it. Opening the device can take longer; a
 * call from another thread then waits until the opening has answered. The lock is a POSIX one:
 * SRC/GUI is built on Linux and macOS only (lean-gtk has no Windows backend).
 *
 * No Lean object is kept: the samples are borrowed for the length of the call, and audio.c copies
 * what it takes. An `IO` function of Lean 4.36 gets no argument for the world and returns an `IO`
 * result object; this file never returns an error.
 */
#include <lean/lean.h>
#include <pthread.h>

#include "audio.h"

enum {
  NOT_ASKED, /* nes_audio_open has not been called */
  READY,     /* it was called and answered 1: a device is open */
  NO_DEVICE  /* it was called and answered 0: the program is silent, for good */
};

static int state = NOT_ASKED;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static lean_obj_res io_bool(int value) { return lean_io_result_mk_ok(lean_box(value != 0)); }
static lean_obj_res io_unit(void) { return lean_io_result_mk_ok(lean_box(0)); }

/* Open the sound device, the first time only. The first answer stays: after a failed opening
   audio.c may hold a half-open device, so it is not asked again. */
LEAN_EXPORT lean_obj_res gui_audio_open(void) {
  pthread_mutex_lock(&lock);
  if (state == NOT_ASKED) state = nes_audio_open() ? READY : NO_DEVICE;
  int ready = state == READY;
  pthread_mutex_unlock(&lock);
  return io_bool(ready);
}

/* Whether a device is open. Never opens one. */
LEAN_EXPORT lean_obj_res gui_audio_ready(void) {
  pthread_mutex_lock(&lock);
  int ready = state == READY;
  pthread_mutex_unlock(&lock);
  return io_bool(ready);
}

/* Give whole samples to the device. A sample is two bytes: an odd last byte is left out, so audio.c
   never sees an odd length, and with fewer than two bytes it is not called at all. */
LEAN_EXPORT lean_obj_res gui_audio_push(b_lean_obj_arg samples) {
  size_t length = lean_sarray_size(samples) & ~(size_t)1;
  pthread_mutex_lock(&lock);
  if (state == READY && length != 0) nes_audio_push(lean_sarray_cptr(samples), length);
  pthread_mutex_unlock(&lock);
  return io_unit();
}

/* Forget the samples that wait to be played. */
LEAN_EXPORT lean_obj_res gui_audio_clear(void) {
  pthread_mutex_lock(&lock);
  if (state == READY) nes_audio_clear();
  pthread_mutex_unlock(&lock);
  return io_unit();
}
