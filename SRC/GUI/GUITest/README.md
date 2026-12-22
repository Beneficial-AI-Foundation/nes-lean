# Tests of the LeanNES window

Run them in `SRC/GUI`: `lake exe gui-tests`, or `lake exe gui-tests <name> …` for some of them. They
need no display and open no sound device. `frames.nes15` needs the test data
(`bash SRC/scripts/fetch-testdata.sh` at the repository root) and fails without it.

The rows are those of `GUI_PLAN.md`, section 4.

| Row | Behaviour | Tests | Not covered by a test here |
|---|---|---|---|
| 1 | Picture 256×240, sizes 1 to 4, starting size, fixed window | `shell.size` `main.sizes` `shell.window` `shell.picture` `app.layout` `app.endToEnd` `main.mac` `mac.sharp` | That a real window manager keeps the size, and the new window that a change of size opens on X11 |
| 2 | 60.0988 frames a second by the clock; at most 2 at once, the rest dropped | `pace.rate` `measure.arithmetic` `pace.fraction` `pace.cap` `pace.anchor` `pace.backwards` `pace.byHand` `frames.nes15` `frames.testProgram` `main.waits` `mac.pace` | The speed on a real screen (`leannes --measure`); the tests use a made-up clock |
| 3 | Sound 44.1 kHz, 16-bit, mono; Game > Sound; silent without a device | `audio.requests` `audio.game` `audio.dropped` `audio.output` `audio.tone` `audio.pieces` `pace.sound` `shell.sound` `app.menus` `frames.nes15` `frames.testProgram` | Sound that is heard: no test opens a device. `scripts/pulse-tone.sh` checks the way to a private sound server; `leannes --check-window` on the Mac counts what the device takes |
| 4 | The keys of the pad: taps, late release, opposite directions, loss of the keyboard | `pad.keys` `pad.layout` `pad.held` `pad.tap` `pad.release` `pad.autorepeat` `pad.opposite` `pad.focus` `pad.twokeys` `pad.reference` `shell.focus` `app.keys` `app.covered` | A real keyboard and its repeat |
| 5 | P pauses with the "Paused" box, R resets | `shell.pause` `shell.reset` `shell.pausedBox` `app.keys` `app.endToEnd` `golden.paused` | |
| 6 | Start screen with the button and three links | `start.links` `main.links` `main.refusedLinks` `main.opener` `start.keyboard` `start.openGame` `start.staleRequest` `start.texts` `start.layout` `app.endToEnd` `golden.start` | That the desktop opens a link |
| 7 | Opening a file: the chooser, the command line, a file dropped on the window | `files.listing` `files.keyboard` `files.browse` `files.cancel` `files.stale` `files.given` `files.dropped` `main.listing` `app.opened` `app.endToEnd` `mac.panel` `mac.refused` | A real drop; the panel of the real AppKit; a file dropped on the app's icon on the Mac, which lean-gtk does not tell |
| 8 | A file that cannot be played: the box with the reason; the limit of 16 MiB | `files.refused` `files.limit` `main.reading` `files.breaking` `app.refused` `mac.refused` `golden.alert` | Real read errors |
| 9 | The title with the file's name | `files.title` `shell.window` `app.endToEnd` | |
| 10 | The menus and their shortcuts | `menus.reference` `menus.status` `menus.conflicts` `menus.pointer` `menus.keyboard` `menus.opened` `menus.layout` `app.menus` `app.keys` `app.endToEnd` `mac.menu` `mac.choose` `mac.shortcut` | The menu bar of the real AppKit |
| 11 | Help > About and Help > Keys | `about.opensAndCloses` `about.link` `about.layout` `keys.opensAndCloses` `keys.layout` `app.covered` `app.endToEnd` | |
| 12 | `--help`, `--version`, `--selftest`, a game file as argument | `main.options` `main.texts` `main.selftest` | Exit codes of the started program |
| 13 | The icon | `main.icon` | The icon on a real desktop, the desktop entry, the macOS bundle |

Design D-e, one frame of the app is one frame of the emulator: `frames.nes15` and
`frames.testProgram` compare 600 frames with `Play.frame`; `ownership.sharing`, `app.ownership` and `mac.ownership`
check that the console is never copied.

The pictures in `golden/` are written by `lake exe gui-tests --update-golden`; see `Golden.lean`.

To check that every name in this file is a test (an unknown name ends with exit code 2 at once):

    lake exe gui-tests $(grep -oE '`[a-z]+\.[a-zA-Z]+`' GUITest/README.md | tr -d '`' | sort -u)
