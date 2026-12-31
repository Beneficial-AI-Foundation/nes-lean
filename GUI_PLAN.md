# Plan: moving the GUI to lean-gtk

Design document for ledger phases W0 to W6 in [PROGRESS.md](PROGRESS.md). The commands and
conventions are in [CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md).
[lean-gtk](https://github.com/Beneficial-AI-Foundation/lean-gtk) is a GUI toolkit written in
Lean 4: the GTK stack rebuilt, not bound. This plan was written against its commit `d7a0124`
(22 December 2026, public API frozen as 0.9) and `main` of this repository at `90f754d`.

*Status on 2026-12-30 (ledger D58):* LeanNES is on lean-gtk on Linux, macOS and Windows, and the Tcl/Tk app
with `SRC/NATIVE` is gone. By the human's decision this did not wait for the gate of section 5 on Linux and
Windows. What the sections below say about the Tcl/Tk app, about Windows without a backend and about what stays
C is how things were when the plan was written. The browser player is still on SDL3 (W6.2).

## 1. What "the GUI" is today

`main` has three user interfaces. None uses GTK.

| | Interface | Made of | Runs on |
|---|---|---|---|
| A | **LeanNES**, the released desktop app | `SRC/NATIVE/window.c` (722 lines of C) and `SRC/NATIVE/window.tcl` (227 lines) on Tcl/Tk 9.0.4, which every release build compiles from source | Linux, macOS, Windows |
| B | **`nes-play`**, the developer window | `SRC/LEAN/CODE/Play.lean`, `Play/native.c`, `Play/app.c` on SDL3 | wherever SDL3 is installed; not released |
| C | **The browser player** | the same `Play/app.c` on Emscripten's SDL3, `SRC/web/shell.html` | GitHub Pages |

All three drive the same pure Lean session, `CODE.Play.Core` (`load`, `frame`, `rgb`, `pcm`).
None of them holds emulator logic. That stays true: this plan changes no file under
`SRC/LEAN/CODE/Nes`, `SPEC` or `PROOF`, and no spec.

## 2. What lean-gtk offers and what it does not

lean-gtk names nes-lean as one of its two first consumers and ships a mock emulator client
(`LeanGtk.NesShell`, the demo `demo-nes`) and a migration guide (`docs/migration/nes-lean.md`)
for it.

| Need | lean-gtk at `d7a0124` |
|---|---|
| Show a 256×240 picture, whole-number zoom | `PixelView` with `.integerNearest` (RGB24, RGBA or indexed) |
| Run by the clock at 60.0988 Hz with a catch-up cap | `GameLoop.Clock`, `GameLoop.subscriptions`; frame messages carry monotone nanoseconds |
| Keys held, key edges, focus loss | `KeyState` (`update`, `pressed`, `window`) |
| Keep the emulator state uniquely referenced | `Runtime.startOwned`; an ownership test with `dbgTraceIfShared` |
| Sound | Not in the toolkit when this was written; since `1c74823` one stream of `LeanGtk.Audio` (see D-d). The program returns PCM as `Cmd.app` |
| Menus, sheets, alerts, buttons, text | `MenuBar`, `Menu`, `MenuCommands`, `Sheet`, `Alert`, `Button`, `Text`; a native menu bar on macOS |
| Open a file | An in-window `FileChooser` whose directory listings the app supplies; file drop onto the window; a native panel on macOS. A choice is a `Grant` (a path and its provenance); the app reads the file |
| Open a web link | `Cmd.openURI`, allowed only after a user gesture |
| Linux | X11, written in Lean at the wire level: no system GUI library is linked. A Wayland driver exists |
| macOS | An AppKit worker in C and Objective-C that owns the main thread |
| **Windows** | **No backend.** Listed after 1.0, not scheduled |
| **Browser** | **No backend.** Listed after 1.0, not scheduled |
| Tests without a display | A headless backend; the runtime is a pure state machine, so a whole session can be replayed in a test |
| Speed | **Not yet.** Seconds of toolkit time for one changed frame at size 3, against lean-gtk's own target of 2 ms (section 5). Its phases 16 (fast image kernels) and 19 (presentation pacing) are to close this |
| Toolchain | `leanprover/lean4:v4.36.0`, the same as here; no Lake dependencies; MIT |

So "all the GUI" can move in steps, not at once:

| Interface | Moves to lean-gtk | When |
|---|---|---|
| A on Linux | yes | built in W1 to W3; becomes the release in W5, once it is fast enough |
| A on macOS | yes | built in W4; becomes the release in W5 |
| A on Windows | not possible yet | stays on Tcl/Tk until lean-gtk has a Windows backend (W6, blocked) |
| B `nes-play` | replaced | removed in W5: the new app is the developer window too |
| C browser | not possible yet | stays on SDL3 and Emscripten until lean-gtk has a web backend (W6, blocked) |

## 3. Design

**D-a. A second Lake package, `SRC/GUI`.** The window becomes Lean code in its own package,
which requires the emulator package (`SRC/LEAN`, by path) and lean-gtk. `SRC/LEAN` keeps no
Lake dependency, so the proof build, CI's main job, VeriLib's atomizer and the certificate's
module list (`CODE.Nes`, `SPEC.NesSpec`, `PROOF.NesProofs`) are untouched. Module names start
with `GUI.`.

**D-b. lean-gtk is a pinned source, taken by path.** `SRC/scripts/fetch-lean-gtk.sh` puts
lean-gtk at one pinned commit into the gitignored folder `deps/lean-gtk`, checking a SHA-256,
as `fetch-testdata.sh` does for test data. `SRC/GUI/lakefile.lean` requires it from that
path. A release build gets the same tree from a `[[source]]` archive in
`veriapps-build.toml`: offline, no URL, no git.

**D-c. The shell is one pure program.** `GUI.Shell` is a lean-gtk
`Program Model Msg Fx Reply`: a model (the `Play.Session`, if a game is loaded; the pad; the
clock; paused, sound, size; which panel is open), a pure `update`, a `scene`, and
`subscriptions`. Everything the outside world must do is an effect value:

| `Fx` | The effect handler (`GUI.Main`, the only `IO`) does |
|---|---|
| `pcm bytes` | hands the frame's samples to the sound queue |
| `soundClear` | drops queued sound (pause, reset, new game) |
| `list ticket` | lists one directory for the file chooser |
| `read grant` | reads the chosen file, at most 16 MiB, and returns its bytes |

**D-d. Sound stays C, and gets smaller.** The three sound back ends inside `window.c` (Core
Audio, winmm, ALSA found at run time) move unchanged into `SRC/NATIVE/audio.c` behind three
functions (`open`, `push`, `clear`). The Tcl/Tk app and the new app both link it.
*Changed on 2026-12-22 (ledger D29, D45, task W5.6):* lean-gtk now has sound, and the new app plays
through it (`SRC/GUI/GUI/Sound.lean`): PulseAudio or PipeWire on Linux, Core Audio on macOS. Only the
Tcl/Tk app links `audio.c`.

**D-e. One frame of the app is one frame of the emulator.** A frame message advances
`GameLoop.Clock` (60.0988 Hz, at most the cap of frames, the rest counted as dropped) and
applies `Play.frame` that many times with the pad polled once per frame. The picture is
`session.rgb`; the sound is `session.ds.out`. Test W2.7 checks this against `Play.frame`
called directly.

**D-f. Tests need no display.** The package's tests drive `update` and the headless runtime:
key mapping, pacing, pause and reset, loading a bad file, the chooser, the menus, golden
pictures of the start screen. An Xvfb script covers the real X11 path.

**D-g. The Tcl/Tk app keeps working until the switch.** W1 to W4 add the new app beside the
old one. Only W5 changes what is released, and only where the gate of section 5 holds.

## 4. What the app must still do

Every row is behaviour of LeanNES 1.0.0. The new app is done when each row has a named test.

| # | Behaviour today | With lean-gtk | Task |
|---|---|---|---|
| 1 | Picture 256×240, sizes 1 to 4, starts at the largest size up to 3 that fits; the window cannot be resized by hand | `PixelView` `.integerNearest`; the size sets the window's size | W2.3 |
| 2 | Runs at 60.0988 frames a second by the clock; when late runs at most 2 frames in one go and drops the rest | `GameLoop.Clock` with cap 2 | W2.2 |
| 3 | Sound 44.1 kHz, 16-bit, mono; Game > Sound turns it off; without a sound device the game runs silently | `Fx.pcm`, `GUI.Sound` (lean-gtk's sound) | W1.3, W2.3 |
| 4 | Arrow keys, X, Z, Enter, Tab or right Shift; a tap between two frames is still seen; a release counts only after 30 ms (X11 repeats a held key as release and press); opposite directions cancel; all keys released when the window loses focus | `KeyState` plus a small latch, in `GUI.Pad` | W2.1 |
| 5 | P pauses and shows "Paused" on a dark box; R resets | model flags, an overlay | W2.3 |
| 6 | Start screen: "Open a Game File…" and three links to free homebrew games | a view with a button and links; `Cmd.openURI` | W2.4 |
| 7 | File > Open Game (Ctrl+O, Cmd+O) opens the system's file dialog; a game file can be given on the command line; on the Mac it can be dropped on the app's icon | the system's dialog, asked by the app itself (D52): AppKit's open panel on macOS, `zenity` or `kdialog` on Linux, the in-window chooser only without them; **new:** a file can be dropped on the window | W2.5, W3.1, W4.2 |
| 8 | A file that is not a playable game: a box "This file cannot be played." with the loader's reason; files over 16 MiB refused | `Alert`; `Play.load`'s error text | W2.5 |
| 9 | Title "LeanNES – <game file name>" | the same, with the name cut to printable characters | W2.5 |
| 10 | Menus File, Game, View, Help (and the app menu on the Mac) with their shortcuts | `MenuCommands` table; native menu bar on macOS | W2.6, W4.2 |
| 11 | Help > About and Help > Keys | `Sheet` | W2.4 |
| 12 | `leannes --help`, `--version`, `--selftest <game> <frames> <out.ppm>` | the same options; `--selftest` runs the shell headless | W3.1 |
| 13 | Icon, desktop entry, `.app` bundle, reopening from the Dock | lean-gtk window icon; packaging | W3.1, W4.3, W5.2 |
| 14 | The app does not use the network | unchanged: a local X11 or AppKit connection; a link is handed to the desktop | W3.2 |

## 5. The gate for switching the release

The Tcl/Tk app runs at size 3 with time to spare. The lean-gtk app replaces it on a platform
only when, on that platform's release machine, with the nes15 game running:

1. at size 3, the toolkit's share of a frame is at most 2 ms (lean-gtk's own target R-NES-8),
   measured as lean-gtk's `--toolkit-3x` probe does but with the app's real frames;
2. over 60 seconds at size 3 no frame is dropped and the picture reaches the display at
   60.0988 frames a second within 1%;
3. every row of section 4 has a passing test, and `--selftest` gives the same picture as the
   Tcl/Tk app and as `nes run`.

Until then the new app is built and tested but not released. Task W3.3 measures 1 and 2 at
the pinned commit and records the numbers here; W5.1 measures again at each new pin.

Measured so far, with lean-gtk's own mock client (`demo-nes`, not yet LeanNES) at `d7a0124`
on the development Mac (Apple silicon), 22 December 2026:

| Probe | Result | Gate |
|---|---|---|
| `demo-nes --toolkit-3x`: toolkit time for one changed frame at size 3 | 4.35 s (median of 10) | 2 ms |
| `demo-nes --headless`: one step at size 1, mock game and sound included | 7.0 ms mean, 7.3 ms maximum | 16.6 ms a frame |

Size 1 fits in a frame; size 3 is about 2000 times too slow today. That is the reference
renderer lean-gtk's phase 16 replaces, and the reason W5 is gated.

Measured with LeanNES itself (task W3.3) at `d7a0124` in the Linux sandbox (arm64, 8 cores, Lean 4.36,
other jobs running, 1-minute load 1 to 8), 22 December 2026. Not comparable with the Mac's numbers
above. **Conditions 1 and 2 both fail.** spritecans is a test program whose picture always changes;
nes15 shows a still title, so it says nothing about the picture rate.

Condition 1, `leannes --measure-toolkit <game> <size>`: the toolkit's time for one changed frame,
median of 10. The emulator itself takes 8 to 9 ms a frame and the conversion of its picture 2 ms.

| Game | Size | With the menu bar in the window | Without it (as on macOS) | Gate |
|---|---|---|---|---|
| spritecans | 1 | 277 ms | 2.8 ms | |
| spritecans | 2 | 1384 ms | 1244 ms | |
| spritecans | 3 | 2617 ms | 2373 ms | 2 ms |
| nes15, with buttons pressed | 3 | 2482 ms | 2332 ms | 2 ms |
| spritecans | 4 | 6686 ms (load 13) | 6420 ms (load 13) | |

Condition 2, `leannes --measure <game> <size> <seconds>` on a private Xvfb, menu bar included, no sound
device. The gate is no dropped frame and 60.0988 pictures a second at size 3 over 60 s.

| Game | Size | Seconds | Frames due | Run | Dropped | Pictures a second |
|---|---|---|---|---|---|---|
| spritecans | 1 | 10 | 606 | 68 | 538 | 3.4 |
| spritecans | 2 | 10 | 660 | 20 | 640 | 0.9 |
| spritecans | 3 | 60 | 3736 | 40 | 3696 | 0.3 |
| spritecans | 4 | 10 | 784 | 6 | 778 | 0.2 |
| nes15, still | 1 | 10 | 601 | 586 | 15 | still |
| nes15, still | 2 | 10 | 601 | 539 | 62 | still |
| nes15, still | 3 | 60 | 3605 | 3456 | 149 | still |
| nes15, still | 4 | 10 | 601 | 339 | 262 | still |

At size 1 without the menu bar lean-gtk copies the pixels, and a whole frame (emulator, conversion,
toolkit) takes about 13 ms of the 16.6 ms. In every other case it computes each pixel with rational
numbers (`DisplayList.sampleImage`, `Aff.mul`, `Aff.inv`; about 80% of the time is in the greatest
common divisor of big numbers).

Measured again after lean-gtk's phase 16, at `61ee9b0`, on the development Mac (Apple M5 Max, macOS
27.2), 22 December 2026, other programs running (1-minute load 7 to 9). **Condition 1 holds on macOS. Condition 2
is not shown yet, and on X11, where the menu bar is in the window, condition 1 still fails.**

Condition 1, `leannes --measure-toolkit` with spritecans, median of 10. The emulator takes about 10 ms a
frame here and the conversion of its picture 0.6 ms.

| Size | With the menu bar in the window | Without it (as on macOS) | Gate |
|---|---|---|---|
| 1 | 36 ms | 3.5 ms | |
| 2 | 106 ms | 1.2 ms | |
| 3 | 223 ms | 0.32 ms | 2 ms |
| 4 | 393 ms | 1.6 ms | |

Condition 2, `leannes --measure` in a native window, spritecans, no sound device, 8 s only:

| Size | Frames due | Run | Dropped | Pictures a second |
|---|---|---|---|---|
| 1 | 481 | 481 | 0 | 53.3 |
| 2 | 481 | 481 | 0 | 53.7 |
| 3 | 481 | 481 | 0 | 53.8 |
| 4 | 481 | 480 | 1 | 51.3 |

The gate asks for 60 s and 60.0988 pictures a second within 1%: the picture rate is too low, and there
is no valid run of 60 s yet (task W4.7).

Measured again after task W4.10, at the same pin and on the same Mac, 22 December 2026, 1-minute load
4 to 10, other programs running (task W4.7). **Conditions 1 and 2 hold on macOS**, measured without a sound
device. Condition 3 is open (rows 7 and 13). X11, with the menu bar in the window, still fails condition 1.

Condition 1, `leannes --measure-toolkit`, median of 10. The emulator takes 8.3 ms a frame and the conversion of
its picture 0.5 ms. A running game is drawn with one pixel a point.

| Game | Size | With the menu bar in the window | Without it (as on macOS) | Gate |
|---|---|---|---|---|
| spritecans | 1 | 29 ms | 2.8 ms | |
| spritecans | 2 | 92 ms | 0.92 ms | |
| spritecans | 3 | 184 ms | 0.22 ms | 2 ms |
| nes15, with buttons pressed | 3 | 188 ms | 0.23 ms | 2 ms |
| spritecans | 4 | 327 ms | 1.3 ms | |

Condition 2, `leannes --measure` in a native window with the menu bar and the panel's service. The rate counts the
pictures handed to macOS; when they reach the glass is not measured. It includes about 0.2 s of loading.

| Game | Size | Seconds | Frames due | Run | Dropped | Pictures a second | Longest gap |
|---|---|---|---|---|---|---|---|
| spritecans | 1 | 8 | 481 | 481 | 0 | 59.4 | 22 ms |
| spritecans | 2 | 8 | 481 | 481 | 0 | 59.3 | 19 ms |
| spritecans | 3 | 60 | 3606 | 3606 | 0 | 59.98 | 20 ms |
| nes15 | 3 | 60 | 3606 | 3607 | 0 | 59.98 | 21 ms |
| spritecans | 4 | 8 | 481 | 481 | 0 | 59.1 | 19 ms |

Measured again at lean-gtk's 1.0.0-rc1, `4943f09` (its PR #23), on the same Mac, 24 December 2026, 1-minute
load 4, other programs running, spritecans (task W5.7). **Conditions 1 and 2 hold on macOS, and condition 1 now
also holds with the menu bar in the window, the layout of X11.** That was measured on the Mac without a
display: Linux itself, with a real X server, is not measured at this pin.

Condition 1, median of 10. The emulator takes 8.3 ms a frame and the conversion of its picture 0.5 ms.

| Size | With the menu bar in the window | Without it (as on macOS) | Gate |
|---|---|---|---|
| 1 | 0.71 ms | 0.12 ms | |
| 2 | 1.15 ms | 0.99 ms | |
| 3 | 1.77 ms | 0.19 ms | 2 ms |
| 4 | 2.68 ms | 1.43 ms | |

Condition 2, in a native window at size 3 for 60 s, no sound device: 3606 frames due, 3606 run, 0 dropped,
60.096 pictures a second, longest gap between frame messages 18.9 ms.

On Linux at the same pin, in CI (GitHub's `ubuntu-24.04`, x86-64, 4 shared cores, Xvfb), 24 December 2026,
spritecans, menu bar in the window, no sound device, two runs on different machines of that kind. **Condition 3's
comparison holds there; conditions 1 and 2 do not.** A shared machine without a screen is not the release
machine that the gate names, so this does not decide the gate.

| | First run | Second run | Gate |
|---|---|---|---|
| Toolkit time for a changed frame at size 3 | 3.96 ms | 3.29 ms | 2 ms |
| The emulator's own time for a frame | 15.1 ms | 11.8 ms | |
| Size 3 for 15 s: frames dropped of those due | 99 of 902 | 0 of 902 | 0 |
| Size 3: pictures a second | 26.3 | 53.2 | 60.1 |

At `d7a0124` size 3 took 2.6 s for one changed frame on Linux. Most of a frame there is now the emulator.

### Wayland (task W3.5)

LeanNES on Linux stays an X11 program; a Wayland desktop shows it through XWayland, like any other X11
program. lean-gtk has a Wayland driver (`LeanGtk.Driver.Wayland`), but at `4943f09`, by its source and its
`docs/safety.md`, it lacks what rows 1, 5, 9 and 13 of section 4 need:

* No title bar or window buttons: it does not ask the desktop for them, and the app would have to draw its own.
* One window whose size the desktop decides: no fixed sizes 1 to 4, and no window with another key.
* The title and the application's name are given once, when the window opens.
* It has not been used on a daily desktop, only against a compositor without a screen.

When these exist, the app would choose Wayland when `WAYLAND_DISPLAY` is set; `GUI.Pad` already has the key codes.

To check by hand on a real Linux desktop, under X11 and under XWayland: the title bar and the icon, that the
window cannot be resized, that keys work at once after each change of size, that a held arrow key does not
stutter, that a link opens the browser, and the sound.

## 6. Milestones

Each phase is one pull request to `main`. The W phases stack on each other, not on phase 6.

| Phase | Name | Exit criterion |
|---|---|---|
| W0 | Plan | `GUI_PLAN.md` is in the repository and the ledger has phases W1 to W6 with `Needs`, `Owns` and `Par` filled in. |
| W1 | Foundations | After `bash SRC/scripts/fetch-lean-gtk.sh`, `lake build` in `SRC/GUI` succeeds from a clean checkout and `lake exe leannes-hello` shows a 256×240 test picture on X11; `SRC/LEAN` still builds and passes `lake test` and guards 1 to 4 with no Lake dependency; the Tcl/Tk app still builds and passes its packaging self-test with sound coming from `SRC/NATIVE/audio.c`. |
| W2 | The shell, without a display | `lake exe gui-tests` in `SRC/GUI` passes; it includes the frame test (600 frames of nes15 and of the release test program through the shell give the same pictures and sound bytes as `Play.frame` called directly), the ownership test, and one named test for each of rows 1 to 11 of section 4. |
| W3 | The Linux app | `SRC/scripts/x11-leannes.sh` passes on a private Xvfb (open a game through the chooser, play, pause, change size, quit); `leannes --selftest` gives the same picture as the Tcl/Tk app and `nes run`; the numbers of gate conditions 1 and 2 are recorded in section 5. |
| W4 | The macOS app | A `LeanNES.app` built from `SRC/GUI` starts on macOS 14 or later, shows the start screen, opens a game from the native panel and from a file dropped on the icon, and plays sound; CI's macOS job runs the native smoke test with picture read-back. |
| W5 | Switch the release (blocked on the gate) | On each platform where section 5 holds: `SRC/packaging/package.py` builds and packs the lean-gtk app, the release recipe no longer builds Tcl/Tk there, two builds give the same bytes, the README describes the new app, and `nes-play` with its SDL3 files is gone. Platforms where the gate does not hold are listed in the pull request and keep the Tcl/Tk app. |
| W6 | Windows and the browser (blocked on lean-gtk) | Not started by the loop. Needs a Windows backend and a web backend in lean-gtk. |

## 7. What stays C, and what goes

| File | Lines | After W5 |
|---|---|---|
| `SRC/NATIVE/window.c` | 722 | Windows only, about 420 lines once the sound code is out |
| `SRC/NATIVE/window.tcl` | 227 | Windows only |
| Tcl 9.0.4 and Tk 9.0.4 source archives | — | built for Windows only |
| `SRC/NATIVE/audio.c` (new) | about 300 | all platforms |
| `SRC/LEAN/CODE/Play.lean`, `Play/native.c` | 131 | removed |
| `SRC/LEAN/CODE/Play/app.c` | 221 | browser only |
| lean-gtk's own C (socket shim; AppKit worker on macOS) | in lean-gtk | linked into the app |

On Linux the released app then links libc and, if present at run time, ALSA. The build needs
no `libx11-dev` or `libxft-dev`.

## 8. Risks

| Risk | What the plan does |
|---|---|
| lean-gtk is not fast enough for size 3 for some time | W1 to W4 do not depend on speed; W5 is gated; nothing is released slower than today |
| lean-gtk is a private repository and this one is public | Q11. Until it is answered, the fetch script needs the developer's own access, CI's GUI job is skipped when it has none, and W5 cannot land |
| lean-gtk's API moves after 0.9 | one pinned commit; a new pin is a task with the whole W test suite as its check |
| A real window manager behaves unlike Xvfb | W3.4 is a manual check on a desktop, recorded in the pull request |
| The emulator state gets copied every frame | the ownership test of W2.2; lean-gtk's guide on `Runtime.startOwned` |
| Two front ends to keep (Tcl/Tk on Windows, lean-gtk elsewhere) | both drive `Play.Core` (they shared `audio.c` until W5.6); rows of section 4 are checked on both by `--selftest` |

## 9. Decisions for the human

The loop does not wait for these. Each has a default, recorded in the ledger.

1. **Q11. Access to lean-gtk.** It is private; this repository, its CI and VeriLib's builders
   are not. Make lean-gtk public, give CI and VeriLib read access, or hold the work back?
   Default: work proceeds locally; W5 waits for the answer.
2. **Q12. Windows.** Keep the Tcl/Tk window there until lean-gtk has a Windows backend
   (default), or release Windows with the command-line emulator only?
3. **Q13. The browser player.** Keep it on SDL3 and Emscripten until lean-gtk has a web
   backend (default)?
4. **Q14. The gate.** Wait for size 3 at full speed (default), or release the lean-gtk app
   earlier at a smaller size?
5. **Q15. Phase order.** The W phases come after phase 6 by default. Run them first?
6. **Q16. Statements about the shell.** `update` is a pure function, so "one frame of the app
   is one frame of the emulator" could be a theorem instead of a test. Default: a test now;
   a theorem is a later phase, outside the certificate's module list.
