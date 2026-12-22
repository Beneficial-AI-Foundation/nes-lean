/*
 * The window layer of LeanNES: starts Lean and Tcl/Tk, runs the emulator by the clock, shows its
 * picture and plays its sound.
 *
 * There is no emulator logic here. The emulator is `Play.Core` (SRC/LEAN/CODE/Play/Core.lean), the
 * same pure Lean code the browser player uses: nes_core_load, nes_core_frame, nes_core_rgb and
 * nes_core_pcm. This file only moves pixels, samples and key states. The window script
 * (window.tcl) has the menus and the start screen and calls the commands made below
 * (nes_load, nes_key, nes_release_all, nes_pause, nes_reset, nes_sound, nes_size).
 *
 * Built the same way on macOS, Linux and Windows. Files next to the program:
 *   macOS    LeanNES.app/Contents/Resources/   Linux  share/leannes/   Windows  lib\
 * each with tcl9.0, tk9.0, tcl9 and window.tcl. No game is included.
 *
 * Sound: audio.c (Core Audio on macOS, winmm.dll on Windows, ALSA on Linux), opened when the window
 * starts: without a sound device the game runs silently.
 */
#include <lean/lean.h>
#include <tcl.h>
#include <tk.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "audio.h"

#if defined(_WIN32)
#include <windows.h>
#define RESOURCES "/lib"
#elif defined(__APPLE__)
#include <time.h>
#define RESOURCES "/../Resources"
#else
#include <time.h>
#define RESOURCES "/../share/leannes"
#endif

#define VERSION "1.0.0"

/* From Lean: the compiled CODE/Play/Core.lean (and everything it imports). */
void lean_initialize_runtime_module(void);
lean_object *initialize_nes_CODE_Play_Core(uint8_t builtin);
lean_object *nes_core_load(lean_object *rom);              /* Except String Session */
lean_object *nes_core_frame(lean_object *s, uint32_t keys); /* consumes s */
lean_object *nes_core_rgb(lean_object *s);                  /* consumes s */
lean_object *nes_core_pcm(lean_object *s);                  /* consumes s */

#define FRAME_NS 16639267ull /* NTSC: 60.0988 frames per second */
#define WIDTH 256
#define HEIGHT 240
#define MAX_GAME_BYTES (16u << 20)

static const char *const USAGE =
  "LeanNES " VERSION ": a NES emulator written in Lean 4, with proofs about the console it emulates.\n"
  "\n"
  "Usage: leannes [<game.nes>]          (LeanNES in the Mac app, LeanNES.exe on Windows)\n"
  "       leannes --help | --version\n"
  "\n"
  "Without a game file the window opens on its start screen: open a game file there or with\n"
  "File > Open Game. No game is included. Keys: arrow keys = control pad, X = A, Z = B,\n"
  "Enter = Start, Tab or right Shift = Select, P = pause, R = reset.\n"
  "\n"
  "  --help      show this text\n"
  "  --version   show the version\n"
  "  --selftest <game.nes> <frames> <out.ppm>\n"
  "              run the game without a window and write the last picture (for the release build)\n";

/* ------------------------------------------------------------------------------------------ */
/* Text for the user                                                                          */

/* A Windows program with a window has no console of its own: write to the console it was started
 * from, or show the text in a message box if there is none. */
static void say(FILE *stream, const char *text) {
#if defined(_WIN32)
  HANDLE handle = GetStdHandle(stream == stderr ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
  if (handle == NULL || handle == INVALID_HANDLE_VALUE || GetFileType(handle) == FILE_TYPE_UNKNOWN) {
    if (AttachConsole(ATTACH_PARENT_PROCESS) && freopen("CONOUT$", "w", stream)) {
      fputs("\n", stream);
    } else {
      MessageBoxA(NULL, text, "LeanNES", MB_OK | (stream == stderr ? MB_ICONERROR : MB_ICONINFORMATION));
      return;
    }
  }
#endif
  fputs(text, stream);
  fflush(stream);
}

static int quiet; /* --selftest: no message boxes */

static int fail(const char *what) {
  fprintf(stderr, "LeanNES: %s\n", what);
#if defined(_WIN32)
  if (!quiet) MessageBoxA(NULL, what, "LeanNES", MB_OK | MB_ICONERROR);
#endif
  return 1;
}

/* ------------------------------------------------------------------------------------------ */
/* Clock                                                                                      */

static uint64_t now_ns(void) {
#if defined(_WIN32)
  static LARGE_INTEGER frequency;
  LARGE_INTEGER count;
  if (!frequency.QuadPart) QueryPerformanceFrequency(&frequency);
  QueryPerformanceCounter(&count);
  return (uint64_t)((double)count.QuadPart * 1e9 / (double)frequency.QuadPart);
#else
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
#endif
}

/* ------------------------------------------------------------------------------------------ */
/* Sound: the three functions of audio.c (audio.h).                                           */

static int audio_ready; /* nes_audio_open answered 1: only then are the other two called */
static int sound_on = 1;

/* ------------------------------------------------------------------------------------------ */
/* The game                                                                                   */

static Tcl_Interp *interp;
static lean_object *session; /* owned Play.Session, or NULL before a game is loaded */
static int paused, reset_wanted, scale = 3;
static uint64_t next_ns;
static Tcl_TimerToken timer;
static unsigned char *pixels; /* the picture at its size on the screen, 4 bytes a pixel */

/* Buttons of controller 1, bit 0..7 = A B Select Start Up Down Left Right. A button pressed since
 * the last frame counts for the next one, so that a tap shorter than a frame reaches the game.
 * A release counts only after 30 ms without a new press: X11 repeats a held key as a release and a
 * press, and the button must stay down meanwhile. */
static uint32_t held, latched, releasing;
static uint64_t released_at[8];

static uint32_t pad_bit(const char *key) {
  static const struct { const char *name; uint32_t bit; } keys[] = {
    {"x", 0x01}, {"X", 0x01}, {"z", 0x02}, {"Z", 0x02},
    {"Tab", 0x04}, {"ISO_Left_Tab", 0x04}, {"Shift_R", 0x04},
    {"Return", 0x08}, {"KP_Enter", 0x08},
    {"Up", 0x10}, {"Down", 0x20}, {"Left", 0x40}, {"Right", 0x80}};
  for (size_t i = 0; i < sizeof keys / sizeof keys[0]; i++)
    if (strcmp(key, keys[i].name) == 0) return keys[i].bit;
  return 0;
}

static uint32_t read_pad(void) {
  uint64_t now = now_ns();
  for (int i = 0; i < 8; i++) {
    uint32_t bit = 1u << i;
    if ((releasing & bit) && now - released_at[i] >= 30000000ull) {
      held &= ~bit;
      releasing &= ~bit;
    }
  }
  uint32_t buttons = held | latched;
  latched = 0;
  /* A real control pad cannot press opposite directions at once; some games break if it does. */
  if ((buttons & 0x30) == 0x30) buttons &= ~0x30u;
  if ((buttons & 0xC0) == 0xC0) buttons &= ~0xC0u;
  return buttons;
}

static void show_picture(void) {
  Tk_PhotoHandle photo = Tk_FindPhoto(interp, "screen");
  if (!photo || !pixels) return;
  int w = WIDTH * scale, h = HEIGHT * scale;
  if (session) {
    lean_inc(session);
    lean_object *rgb = nes_core_rgb(session);
    const uint8_t *from = lean_sarray_cptr(rgb);
    for (int y = 0; y < HEIGHT; y++) {
      unsigned char *row = pixels + (size_t)y * scale * w * 4;
      for (int x = 0; x < WIDTH; x++) {
        const uint8_t *p = from + (y * WIDTH + x) * 3;
        for (int k = 0; k < scale; k++) {
          unsigned char *q = row + ((size_t)x * scale + k) * 4;
          q[0] = p[0]; q[1] = p[1]; q[2] = p[2]; q[3] = 255;
        }
      }
      for (int k = 1; k < scale; k++) memcpy(row + (size_t)k * w * 4, row, (size_t)w * 4);
    }
    lean_dec(rgb);
  }
  Tk_PhotoImageBlock block;
  block.pixelPtr = pixels;
  block.width = w;
  block.height = h;
  block.pitch = w * 4;
  block.pixelSize = 4;
  block.offset[0] = 0; block.offset[1] = 1; block.offset[2] = 2; block.offset[3] = 3;
  Tk_PhotoPutBlock(interp, photo, &block, 0, 0, w, h, TK_PHOTO_COMPOSITE_SET);
}

static void run_frame(void) {
  uint32_t keys = read_pad() | (reset_wanted ? 0x200u : 0u);
  reset_wanted = 0;
  session = nes_core_frame(session, keys);
  if (audio_ready && sound_on) {
    lean_inc(session);
    lean_object *pcm_bytes = nes_core_pcm(session);
    nes_audio_push(lean_sarray_cptr(pcm_bytes), lean_sarray_size(pcm_bytes));
    lean_dec(pcm_bytes);
  }
}

static void tick(void *data);

static void schedule(void) {
  int ms = 50;
  if (session && !paused) {
    uint64_t now = now_ns();
    ms = next_ns > now ? (int)((next_ns - now) / 1000000) : 0;
    /* Never 0: Tk redraws the window when no event is waiting, and a timer that is always due
       would keep it from ever doing so on a computer that only just keeps up. */
    if (ms < 1) ms = 1;
    if (ms > 16) ms = 16;
  }
  timer = Tcl_CreateTimerHandler(ms, tick, NULL);
}

/* Frames are due every 1/60.0988 s by the clock; at most 2 at a time, then the schedule restarts (a
 * computer that is too slow plays the game more slowly instead of not answering). */
static void tick(void *data) {
  (void)data;
  timer = NULL;
  if (session && !paused) {
    uint64_t now = now_ns();
    int ran = 0;
    while (now >= next_ns && ran < 2) {
      run_frame();
      next_ns += FRAME_NS;
      ran++;
    }
    if (now >= next_ns) next_ns = now + FRAME_NS;
    if (ran) show_picture();
  }
  schedule();
}

/* ------------------------------------------------------------------------------------------ */
/* Commands for window.tcl                                                                    */

/* `nes_load <bytes>`: start the game in these bytes (an iNES file). An error says why not. */
static int load_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  if (count != 2) {
    Tcl_WrongNumArgs(tcl, 1, words, "bytes");
    return TCL_ERROR;
  }
  Tcl_Size length = 0;
  unsigned char *bytes = Tcl_GetBytesFromObj(tcl, words[1], &length);
  if (!bytes) return TCL_ERROR;
  if ((size_t)length > MAX_GAME_BYTES) {
    Tcl_SetObjResult(tcl, Tcl_NewStringObj("the file is too large for a NES game", -1));
    return TCL_ERROR;
  }
  lean_object *rom = lean_alloc_sarray(1, (size_t)length, (size_t)length);
  memcpy(lean_sarray_cptr(rom), bytes, (size_t)length);
  lean_object *result = nes_core_load(rom);
  if (lean_obj_tag(result) == 0) { /* Except.error message */
    Tcl_SetObjResult(tcl, Tcl_NewStringObj(lean_string_cstr(lean_ctor_get(result, 0)), -1));
    lean_dec(result);
    return TCL_ERROR;
  }
  lean_object *loaded = lean_ctor_get(result, 0);
  lean_inc(loaded);
  lean_dec(result);
  if (session) lean_dec(session);
  session = loaded;
  paused = 0;
  reset_wanted = 0;
  latched = 0;
  next_ns = now_ns();
  if (audio_ready) nes_audio_clear();
  show_picture();
  return TCL_OK;
}

/* `nes_key <keysym> <1 = pressed | 0 = released>`: answers 1 when the key is a button of the pad. */
static int key_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  int down;
  if (count != 3) {
    Tcl_WrongNumArgs(tcl, 1, words, "keysym down");
    return TCL_ERROR;
  }
  if (Tcl_GetBooleanFromObj(tcl, words[2], &down) != TCL_OK) return TCL_ERROR;
  uint32_t bit = pad_bit(Tcl_GetString(words[1]));
  if (bit) {
    int index = 0;
    while (!((bit >> index) & 1)) index++;
    if (down) {
      held |= bit;
      latched |= bit;
      releasing &= ~bit;
    } else {
      releasing |= bit;
      released_at[index] = now_ns();
    }
  }
  Tcl_SetObjResult(tcl, Tcl_NewBooleanObj(bit != 0));
  return TCL_OK;
}

/* `nes_release_all`: the window lost the keyboard; no button stays pressed. */
static int release_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data; (void)tcl; (void)count; (void)words;
  held = latched = releasing = 0;
  return TCL_OK;
}

/* `nes_pause ?on?`: answers whether the game is paused (always 0 without a game). */
static int pause_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  if (count > 2) {
    Tcl_WrongNumArgs(tcl, 1, words, "?on?");
    return TCL_ERROR;
  }
  if (count == 2 && session) {
    int on;
    if (Tcl_GetBooleanFromObj(tcl, words[1], &on) != TCL_OK) return TCL_ERROR;
    if (paused && !on) next_ns = now_ns();
    paused = on;
    if (paused && audio_ready) nes_audio_clear();
  }
  Tcl_SetObjResult(tcl, Tcl_NewBooleanObj(session && paused));
  return TCL_OK;
}

/* `nes_reset`: press the console's reset button before the next frame. */
static int reset_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data; (void)tcl; (void)count; (void)words;
  if (session) reset_wanted = 1;
  return TCL_OK;
}

/* `nes_sound ?on?`: answers whether sound is on; also 0 when the computer gives no sound device. */
static int sound_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  if (count == 2) {
    if (Tcl_GetBooleanFromObj(tcl, words[1], &sound_on) != TCL_OK) return TCL_ERROR;
    if (!sound_on && audio_ready) nes_audio_clear();
  }
  Tcl_SetObjResult(tcl, Tcl_NewBooleanObj(sound_on && audio_ready));
  return TCL_OK;
}

/* `nes_size <1..6>`: the picture's size, in screen pixels per NES pixel. */
static int size_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  int n;
  if (count != 2) {
    Tcl_WrongNumArgs(tcl, 1, words, "scale");
    return TCL_ERROR;
  }
  if (Tcl_GetIntFromObj(tcl, words[1], &n) != TCL_OK) return TCL_ERROR;
  if (n < 1 || n > 6) {
    Tcl_SetObjResult(tcl, Tcl_NewStringObj("the size must be 1 to 6", -1));
    return TCL_ERROR;
  }
  unsigned char *bigger = calloc((size_t)WIDTH * n * HEIGHT * n, 4);
  if (!bigger) {
    Tcl_SetObjResult(tcl, Tcl_NewStringObj("not enough memory", -1));
    return TCL_ERROR;
  }
  for (size_t i = 3; i < (size_t)WIDTH * n * HEIGHT * n * 4; i += 4) bigger[i] = 255;
  free(pixels);
  pixels = bigger;
  scale = n;
  Tk_PhotoHandle photo = Tk_FindPhoto(tcl, "screen");
  if (photo) Tk_PhotoSetSize(tcl, photo, WIDTH * n, HEIGHT * n);
  show_picture();
  return TCL_OK;
}

/* ------------------------------------------------------------------------------------------ */
/* Start                                                                                      */

static void set_environment(const char *name, const char *value) {
#if defined(_WIN32)
  _putenv_s(name, value);
#else
  setenv(name, value, 1);
#endif
}

static int run_window(const char *program, const char *game) {
  Tcl_FindExecutable(program);
  const char *found = Tcl_GetNameOfExecutable();
  if (!found) return fail("cannot find the program's own folder");

  char folder[4096], path[4400];
  if (strlen(found) >= sizeof folder) return fail("the path of the program is too long");
  strcpy(folder, found);
#if !defined(_WIN32)
  /* Through a symbolic link (/usr/bin/leannes) to the real place. */
  char *real = realpath(found, NULL);
  if (real && strlen(real) < sizeof folder) strcpy(folder, real);
  free(real);
#endif
  char *end = folder;
  for (char *p = folder; *p; p++) if (*p == '/' || *p == '\\') end = p;
  *end = 0;

  /* Our own Tcl/Tk files, not those of another Tcl/Tk on this computer. */
  snprintf(path, sizeof path, "%s" RESOURCES "/tcl9.0", folder);
  set_environment("TCL_LIBRARY", path);
  snprintf(path, sizeof path, "%s" RESOURCES "/tk9.0", folder);
  set_environment("TK_LIBRARY", path);
  snprintf(path, sizeof path, "%s" RESOURCES, folder);
  char resources[4400];
  snprintf(resources, sizeof resources, "%s", path);
  snprintf(path, sizeof path, "%s" RESOURCES "/window.tcl", folder);

  audio_ready = nes_audio_open();

  interp = Tcl_CreateInterp();
  /* Without a startup script Tk on macOS would open an interactive console. */
  Tcl_SetStartupScript(Tcl_NewStringObj(path, -1), "utf-8");
  Tcl_SetVar2(interp, "tcl_interactive", NULL, "0", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "argv0", NULL, "LeanNES", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "argc", NULL, "0", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "argv", NULL, "", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "version", NULL, VERSION, TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "resources", NULL, resources, TCL_GLOBAL_ONLY);
  Tcl_SetVar2(interp, "first_game", NULL, game ? game : "", TCL_GLOBAL_ONLY);
  if (Tcl_Init(interp) != TCL_OK || Tk_Init(interp) != TCL_OK) return fail(Tcl_GetStringResult(interp));
  Tcl_CreateObjCommand(interp, "nes_load", load_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_key", key_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_release_all", release_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_pause", pause_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_reset", reset_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_sound", sound_command, NULL, NULL);
  Tcl_CreateObjCommand(interp, "nes_size", size_command, NULL, NULL);
  if (Tcl_EvalFile(interp, path) != TCL_OK) return fail(Tcl_GetStringResult(interp));
  schedule();
  Tk_MainLoop();
  return 0;
}

/* `--selftest <game> <frames> <out.ppm>`: the same Lean calls as the window, without a window, for
 * the release build. Prints the number of sound samples and how many of them are not silent. */
static int selftest(const char *game, const char *frames_text, const char *out) {
  FILE *file = fopen(game, "rb");
  if (!file) return fail("selftest: cannot open the game file");
  unsigned char *bytes = malloc(MAX_GAME_BYTES);
  size_t length = bytes ? fread(bytes, 1, MAX_GAME_BYTES, file) : 0;
  fclose(file);
  if (!length) return fail("selftest: cannot read the game file");
  lean_object *rom = lean_alloc_sarray(1, length, length);
  memcpy(lean_sarray_cptr(rom), bytes, length);
  free(bytes);
  lean_object *result = nes_core_load(rom);
  if (lean_obj_tag(result) == 0) return fail(lean_string_cstr(lean_ctor_get(result, 0)));
  lean_object *s = lean_ctor_get(result, 0);
  lean_inc(s);
  lean_dec(result);
  long frames = strtol(frames_text, NULL, 10);
  size_t samples = 0, sounding = 0;
  for (long i = 0; i < frames; i++) {
    s = nes_core_frame(s, 0);
    lean_inc(s);
    lean_object *pcm_bytes = nes_core_pcm(s);
    const uint8_t *p = lean_sarray_cptr(pcm_bytes);
    size_t n = lean_sarray_size(pcm_bytes) / 2;
    for (size_t k = 0; k < n; k++) sounding += (p[2 * k] | p[2 * k + 1]) != 0;
    samples += n;
    lean_dec(pcm_bytes);
  }
  lean_inc(s);
  lean_object *rgb = nes_core_rgb(s);
  FILE *picture = fopen(out, "wb");
  if (!picture) return fail("selftest: cannot write the picture");
  fprintf(picture, "P6\n%d %d\n255\n", WIDTH, HEIGHT);
  fwrite(lean_sarray_cptr(rgb), 1, lean_sarray_size(rgb), picture);
  fclose(picture);
  lean_dec(rgb);
  lean_dec(s);
  printf("selftest: %ld frames, %zu sound samples, %zu of them not silent\n", frames, samples, sounding);
  return 0;
}

int main(int argc, char **argv) {
#if defined(_WIN32)
  SetProcessDpiAwarenessContext(DPI_AWARENESS_CONTEXT_SYSTEM_AWARE);
#endif
  /* An older macOS adds -psn_... when the Finder starts an app. */
  const char *words[8];
  int count = 0;
  for (int i = 1; i < argc; i++) {
#if defined(__APPLE__)
    if (strncmp(argv[i], "-psn_", 5) == 0) continue;
#endif
    if (count == 8) { count = 9; break; }
    words[count++] = argv[i];
  }
  const char *first = count ? words[0] : "";
  if (count == 1 && (strcmp(first, "--help") == 0 || strcmp(first, "-h") == 0
#if defined(_WIN32)
                     || strcmp(first, "/?") == 0
#endif
                     )) {
    say(stdout, USAGE);
    return 0;
  }
  if (count == 1 && strcmp(first, "--version") == 0) {
    say(stdout, "LeanNES " VERSION "\n");
    return 0;
  }
  int test = count == 4 && strcmp(first, "--selftest") == 0;
  if (!test && (count > 1 || (count == 1 && first[0] == '-'))) {
    char text[4096];
    snprintf(text, sizeof text, "LeanNES: %s\n\n%s",
             count == 1 ? "unknown option" : "give at most one game file", USAGE);
    say(stderr, text);
    return 2;
  }
  lean_initialize_runtime_module();
  lean_object *ready = initialize_nes_CODE_Play_Core(1);
  if (!lean_io_result_is_ok(ready)) {
    lean_io_result_show_error(ready);
    return 1;
  }
  lean_dec_ref(ready);
  lean_io_mark_end_initialization();
  if (test) {
    quiet = 1;
    return selftest(words[1], words[2], words[3]);
  }
  return run_window(argv[0], count == 1 ? first : NULL);
}
