/*
 * The sound output of LeanNES: the three functions of audio.h, over the sound system of the computer.
 *
 *   macOS    Core Audio (AudioQueue)
 *   Windows  the wave-out functions of winmm.dll
 *   Linux    ALSA (libasound.so.2)
 *
 * winmm.dll and libasound.so.2 are looked up at run time, by nes_audio_open: without them, or without
 * a sound device, nes_audio_open answers 0 and the program runs silently.
 *
 * Plain C: this file includes no Tcl, Tk or Lean header and uses nothing of window.c, so another
 * program can link it as it is.
 */
#include "audio.h"

#include <string.h>

#if defined(_WIN32)
#include <windows.h>
#include <mmsystem.h>
#elif defined(__APPLE__)
#include <AudioToolbox/AudioToolbox.h>
#include <pthread.h>
#else
#include <dlfcn.h>
#include <errno.h>
#endif

/* ------------------------------------------------------------------------------------------ */
/* Sound: 44.1 kHz, mono, 16-bit samples, as Play.Core makes them.                            */

#define RATE 44100
#define AUDIO_MAX (RATE / 10) /* at most 100 ms waiting to be played; more is dropped */

#if defined(__APPLE__)
#define RING 32768
static int16_t ring[RING];
static size_t ring_read, ring_count;
static pthread_mutex_t ring_lock = PTHREAD_MUTEX_INITIALIZER;
static AudioQueueRef queue;

/* Core Audio asks for the next samples on its own thread. Silence when there are none. */
static void fill(void *user, AudioQueueRef q, AudioQueueBufferRef buffer) {
  (void)user;
  int16_t *out = buffer->mAudioData;
  size_t want = buffer->mAudioDataBytesCapacity / 2;
  pthread_mutex_lock(&ring_lock);
  for (size_t i = 0; i < want; i++) {
    if (ring_count) {
      out[i] = ring[ring_read];
      ring_read = (ring_read + 1) % RING;
      ring_count--;
    } else {
      out[i] = 0;
    }
  }
  pthread_mutex_unlock(&ring_lock);
  buffer->mAudioDataByteSize = (UInt32)(want * 2);
  AudioQueueEnqueueBuffer(q, buffer, 0, NULL);
}

int nes_audio_open(void) {
  AudioStreamBasicDescription format;
  memset(&format, 0, sizeof format);
  format.mSampleRate = RATE;
  format.mFormatID = kAudioFormatLinearPCM;
  format.mFormatFlags = kLinearPCMFormatFlagIsSignedInteger | kLinearPCMFormatFlagIsPacked;
  format.mBytesPerPacket = 2;
  format.mFramesPerPacket = 1;
  format.mBytesPerFrame = 2;
  format.mChannelsPerFrame = 1;
  format.mBitsPerChannel = 16;
  if (AudioQueueNewOutput(&format, fill, NULL, NULL, NULL, 0, &queue) != noErr) return 0;
  for (int i = 0; i < 3; i++) {
    AudioQueueBufferRef buffer;
    if (AudioQueueAllocateBuffer(queue, 1024 * 2, &buffer) != noErr) return 0;
    fill(NULL, queue, buffer);
  }
  return AudioQueueStart(queue, NULL) == noErr;
}

void nes_audio_push(const uint8_t *bytes, size_t length) {
  pthread_mutex_lock(&ring_lock);
  for (size_t i = 0; i + 1 < length && ring_count < AUDIO_MAX; i += 2) {
    ring[(ring_read + ring_count) % RING] = (int16_t)(uint16_t)(bytes[i] | (bytes[i + 1] << 8));
    ring_count++;
  }
  pthread_mutex_unlock(&ring_lock);
}

void nes_audio_clear(void) {
  pthread_mutex_lock(&ring_lock);
  ring_count = 0;
  pthread_mutex_unlock(&ring_lock);
}

#elif defined(_WIN32)
typedef MMRESULT(WINAPI *wave_open_fn)(LPHWAVEOUT, UINT, LPCWAVEFORMATEX, DWORD_PTR, DWORD_PTR, DWORD);
typedef MMRESULT(WINAPI *wave_header_fn)(HWAVEOUT, LPWAVEHDR, UINT);
typedef MMRESULT(WINAPI *wave_reset_fn)(HWAVEOUT);
static wave_open_fn wave_open;
static wave_header_fn wave_prepare, wave_unprepare, wave_write;
static wave_reset_fn wave_reset;
#define BLOCKS 8
#define BLOCK_SAMPLES 2048
static HWAVEOUT wave;
static WAVEHDR header[BLOCKS];
static int16_t block[BLOCKS][BLOCK_SAMPLES];

int nes_audio_open(void) {
  HMODULE winmm = LoadLibraryW(L"winmm.dll");
  if (!winmm) return 0;
  wave_open = (wave_open_fn)(void (*)(void))GetProcAddress(winmm, "waveOutOpen");
  wave_prepare = (wave_header_fn)(void (*)(void))GetProcAddress(winmm, "waveOutPrepareHeader");
  wave_unprepare = (wave_header_fn)(void (*)(void))GetProcAddress(winmm, "waveOutUnprepareHeader");
  wave_write = (wave_header_fn)(void (*)(void))GetProcAddress(winmm, "waveOutWrite");
  wave_reset = (wave_reset_fn)(void (*)(void))GetProcAddress(winmm, "waveOutReset");
  if (!wave_open || !wave_prepare || !wave_unprepare || !wave_write || !wave_reset) return 0;
  WAVEFORMATEX format;
  memset(&format, 0, sizeof format);
  format.wFormatTag = WAVE_FORMAT_PCM;
  format.nChannels = 1;
  format.nSamplesPerSec = RATE;
  format.nAvgBytesPerSec = RATE * 2;
  format.nBlockAlign = 2;
  format.wBitsPerSample = 16;
  return wave_open(&wave, WAVE_MAPPER, &format, 0, 0, CALLBACK_NULL) == MMSYSERR_NOERROR;
}

static int blocks_queued(void) {
  int n = 0;
  for (int i = 0; i < BLOCKS; i++) n += (header[i].dwFlags & WHDR_INQUEUE) != 0;
  return n;
}

/* Hand one block to Windows: these samples, or silence when `bytes` is NULL. */
static void write_block(const uint8_t *bytes, size_t samples) {
  for (int i = 0; i < BLOCKS; i++) {
    WAVEHDR *h = &header[i];
    if (h->dwFlags & WHDR_INQUEUE) continue;
    if (h->dwFlags & WHDR_PREPARED) wave_unprepare(wave, h, sizeof *h);
    if (samples > BLOCK_SAMPLES) samples = BLOCK_SAMPLES;
    if (bytes) memcpy(block[i], bytes, samples * 2);
    else memset(block[i], 0, samples * 2);
    memset(h, 0, sizeof *h);
    h->lpData = (LPSTR)block[i];
    h->dwBufferLength = (DWORD)(samples * 2);
    if (wave_prepare(wave, h, sizeof *h) == MMSYSERR_NOERROR) wave_write(wave, h, sizeof *h);
    return;
  }
}

void nes_audio_push(const uint8_t *bytes, size_t length) {
  int queued = blocks_queued();
  if (queued == 0) write_block(NULL, RATE / 30); /* after a gap: a cushion of two frames */
  if (queued * 735 >= AUDIO_MAX) return;
  write_block(bytes, length / 2);
}

void nes_audio_clear(void) { wave_reset(wave); }

#else
typedef struct snd_pcm snd_pcm_t;
static int (*pcm_open)(snd_pcm_t **, const char *, int, int);
static int (*pcm_set_params)(snd_pcm_t *, int, int, unsigned, unsigned, int, unsigned);
static long (*pcm_writei)(snd_pcm_t *, const void *, unsigned long);
static int (*pcm_recover)(snd_pcm_t *, int, int);
static int (*pcm_drop)(snd_pcm_t *);
static int (*pcm_prepare)(snd_pcm_t *);
static snd_pcm_t *pcm;
static const int16_t silence[RATE / 30];

static void quiet_alsa(const char *file, int line, const char *function, int error, const char *format, ...) {
  (void)file; (void)line; (void)function; (void)error; (void)format;
}

int nes_audio_open(void) {
  void *alsa = dlopen("libasound.so.2", RTLD_NOW | RTLD_LOCAL);
  if (!alsa) return 0;
  *(void **)&pcm_open = dlsym(alsa, "snd_pcm_open");
  *(void **)&pcm_set_params = dlsym(alsa, "snd_pcm_set_params");
  *(void **)&pcm_writei = dlsym(alsa, "snd_pcm_writei");
  *(void **)&pcm_recover = dlsym(alsa, "snd_pcm_recover");
  *(void **)&pcm_drop = dlsym(alsa, "snd_pcm_drop");
  *(void **)&pcm_prepare = dlsym(alsa, "snd_pcm_prepare");
  if (!pcm_open || !pcm_set_params || !pcm_writei || !pcm_recover || !pcm_drop || !pcm_prepare) return 0;
  /* ALSA writes its own messages to the terminal, for example on a computer without a sound card;
     the game then runs silently, which says enough. */
  int (*set_error_handler)(void (*)(const char *, int, const char *, int, const char *, ...));
  *(void **)&set_error_handler = dlsym(alsa, "snd_lib_error_set_handler");
  if (set_error_handler) set_error_handler(quiet_alsa);
  /* stream 0 = playback, mode 1 = do not wait; format 2 = signed 16-bit little-endian,
     access 3 = interleaved; 1 channel; let ALSA convert the rate; 100 ms of buffer. */
  if (pcm_open(&pcm, "default", 0, 1) < 0) return 0;
  if (pcm_set_params(pcm, 2, 3, 1, RATE, 1, 100000) < 0) return 0;
  return 1;
}

void nes_audio_push(const uint8_t *bytes, size_t length) {
  long written = pcm_writei(pcm, bytes, length / 2);
  if (written >= 0 || written == -EAGAIN) return;
  /* An underrun or a suspended device: start again, with a little silence first. */
  if (pcm_recover(pcm, (int)written, 1) < 0) return;
  pcm_writei(pcm, silence, sizeof silence / 2);
  pcm_writei(pcm, bytes, length / 2);
}

void nes_audio_clear(void) {
  pcm_drop(pcm);
  pcm_prepare(pcm);
}
#endif
