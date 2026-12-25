#!/usr/bin/env bash
# LeanNES (the window on lean-gtk) on an X11 display, driven with the keyboard and, for the
# size, the mouse (GUI_PLAN.md section 4, row 14; task W3.2): start, open nes15 through the file chooser,
# press Start, pause, go on, choose size 2, open another game through the desktop's file dialog and quit with
# Ctrl+Q. The desktop's dialogs, zenity and kdialog, are stand-ins: at first they fail, so that the chooser in
# the window is used, and later zenity "chooses" a file. It checks the window's title and size, that the picture changes while the game runs and stands
# still while it is paused, that the program ends with exit code 0, and that it never made a network
# socket: every socket call of the program and its children is recorded with strace.
#
# The check runs on a private X server (Xvfb), never on the display of the session, and without a sound
# server. The same keys are pressed without a display by the test app.chooserKeys.
#
# Usage: SRC/scripts/x11-leannes.sh [path to leannes]
#   default: SRC/GUI/.lake/build/bin/leannes (build it first: `lake build` in SRC/GUI)
# Needs: xvfb-run, xdotool, ImageMagick's `import`, strace, python3 and nes15
# (`bash SRC/scripts/fetch-testdata.sh --no-harte`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BIN="${1:-$ROOT/SRC/GUI/.lake/build/bin/leannes}"
ROM="$ROOT/SRC/LEAN/testdata/nes-test-roms/nes15-1.0.0/nes15-NTSC.nes"

if [ "${X11_LEANNES_INNER:-}" != 1 ]; then
  for tool in xvfb-run xdotool import strace python3; do
    command -v "$tool" >/dev/null || { echo "x11-leannes: $tool is not installed" >&2; exit 2; }
  done
  [ -x "$BIN" ] || { echo "x11-leannes: no program at $BIN (run lake build in SRC/GUI)" >&2; exit 2; }
  [ -f "$ROM" ] || { echo "x11-leannes: no $ROM (run SRC/scripts/fetch-testdata.sh --no-harte)" >&2; exit 2; }
  BIN="$(cd "$(dirname "$BIN")" && pwd)/$(basename "$BIN")"
  X11_LEANNES_INNER=1 exec xvfb-run -a -s "-screen 0 1280x1024x24" bash "${BASH_SOURCE[0]}" "$BIN"
fi

WORK="$(mktemp -d)"
pid=""
cleanup() {
  [ -n "$pid" ] && kill "$pid" 2>/dev/null || true
  rm -rf "$WORK"
}
trap cleanup EXIT
# Say what is on the screen; with SHOTS, a folder, also keep a picture of it.
fail() {
  echo "x11-leannes: FAIL, $1" >&2
  for id in $(xdotool search --onlyvisible --name . 2>/dev/null || true); do
    echo "on the screen: $id \"$(xdotool getwindowname "$id")\" $(xdotool getwindowgeometry "$id" | tail -1)" >&2
  done
  cat "$WORK/errors" >&2 || true
  [ -z "${SHOTS:-}" ] || { mkdir -p "$SHOTS"; import -silent -window root "$SHOTS/x11-leannes.png" || true; }
  exit 1
}

# The window whose title ends like this, once it is on the screen. A new size is a new window. The pattern
# is ASCII only; the whole title is compared afterwards.
window() {
  timeout 30 xdotool search --sync --onlyvisible --name "$1\$" | tail -1
}
shot() { import -silent -window "$wid" -depth 8 "rgb:$1"; }
# One key after another, with time for a picture between them: what a key does depends on what is shown.
key() { for k in "$@"; do xdotool key --clearmodifiers "$k"; sleep 0.3; done; }
# Take pictures for at most $2 seconds until one differs from the first (changes), or see that none
# does (still).
changes() {
  shot "$WORK/a"
  local stop=$((SECONDS + $1))
  while [ $SECONDS -lt "$stop" ]; do
    sleep 0.2; shot "$WORK/b"
    cmp -s "$WORK/a" "$WORK/b" || return 0
  done
  return 1
}
focus() { xdotool windowfocus --sync "$wid"; sleep 0.3; }

mkdir "$WORK/games" "$WORK/run"
cp "$ROM" "$WORK/games/nes15.nes"
# In another folder: a second game in the first one would change where Tab goes in the chooser.
mkdir "$WORK/more"
cp "$ROM" "$WORK/more/another game.nes"
mkdir "$WORK/bin"
cat > "$WORK/bin/zenity" <<'EOF'
#!/bin/sh
here="$(dirname "$0")"
[ -f "$here/choice" ] || exit 255
printf '%s\n' "$@" > "$here/asked"
sleep 1
cat "$here/choice"
EOF
printf '#!/bin/sh\nexit 255\n' > "$WORK/bin/kdialog"
chmod +x "$WORK/bin/zenity" "$WORK/bin/kdialog"
cd "$WORK/games"
# No sound server and no message bus can be found.
env -u PULSE_SERVER -u DBUS_SESSION_BUS_ADDRESS XDG_RUNTIME_DIR="$WORK/run" HOME="$WORK" \
  PATH="$WORK/bin:$PATH" \
  strace -f -qq -e trace=socket -o "$WORK/sockets" "$BIN" 2> "$WORK/errors" &
pid=$!

wid="$(window '^LeanNES')" || fail "no start screen within 30 s"
echo "start screen: $(xdotool getwindowgeometry "$wid" | tail -1 | sed 's/^ *//')"
focus
key ctrl+o
# At size 2 and 3 the chooser has room in the same window; give the folder a moment to be listed.
sleep 1
key Tab Tab Tab Tab Return Tab Tab Return
wid="$(window nes15)" || fail "no window with the game's title"
title="$(xdotool getwindowname "$wid")"
echo "title: $title"
[ "$title" = "LeanNES – nes15" ] || fail "another title was expected"
eval "$(xdotool getwindowgeometry --shell "$wid" | grep -E '^(WIDTH|HEIGHT)=')"
echo "size: ${WIDTH}x$HEIGHT"
[ $((WIDTH % 256)) = 0 ] || fail "the window is not a whole number of times 256 pixels wide"
focus

sleep 2
shot "$WORK/title"
[ "$(python3 -I -c 'import sys; print(len(set(open(sys.argv[1], "rb").read())))' "$WORK/title")" -gt 2 ] ||
  fail "the game shows an empty picture"
# Start leaves the title screen.
xdotool keydown Return; sleep 0.2; xdotool keyup Return
sleep 2
shot "$WORK/started"
cmp -s "$WORK/title" "$WORK/started" && fail "the picture is the same after Start"
echo "Start: the picture changed"

# P pauses: a sign over the picture. Then nothing moves, whatever is pressed.
key p
sleep 0.7
shot "$WORK/paused"
cmp -s "$WORK/started" "$WORK/paused" && fail "no sign after P"
xdotool keydown Return; sleep 0.2; xdotool keyup Return
changes 2 && fail "the picture changes while the game is paused"
echo "P: the sign is shown and the picture stands still"
key p
sleep 0.7
shot "$WORK/on"
cmp -s "$WORK/paused" "$WORK/on" && fail "the sign stays after the second P"
echo "P: the game goes on"

# View > Size 2×, with the mouse: the places follow from GUI.Menus (headingWidth, rowHeight, menuHeight).
# Another size is another window.
xdotool mousemove --window "$wid" 118 12 click 1; sleep 0.4
xdotool mousemove --window "$wid" 140 61 click 1
WIDTH=0
for _ in $(seq 50); do
  sleep 0.2
  wid="$(xdotool search --onlyvisible --name 'nes15$' 2>/dev/null | tail -1)" || true
  [ -n "$wid" ] || continue
  eval "$(xdotool getwindowgeometry --shell "$wid" 2>/dev/null | grep -E '^(WIDTH|HEIGHT)=')" || true
  [ "$WIDTH" = 512 ] && break
done
[ "$WIDTH" = 512 ] || fail "the window is $WIDTH pixels wide after View > Size 2×"
echo "size 2: ${WIDTH}x$HEIGHT"
focus

echo "$WORK/more/another game.nes" > "$WORK/bin/choice"
key ctrl+o
wid="$(window 'another game')" || fail "no window with the title of the game from the desktop's dialog"
grep -qx -- "--filename=$WORK/games/" "$WORK/bin/asked" || fail "the dialog was given another folder"
[ "$(xdotool getwindowname "$wid")" = "LeanNES – another game" ] || fail "another title was expected"
echo "desktop dialog: the chosen game runs"
focus

xdotool key --clearmodifiers ctrl+q
code=0
wait "$pid" || code=$?
pid=""
echo "exit code after Ctrl+Q: $code"
[ "$code" = 0 ] || fail "exit code $code"

[ -s "$WORK/sockets" ] || fail "strace recorded no socket, not even the one to the X server"
others="$(grep -E 'socket\(' "$WORK/sockets" | grep -v 'socket(AF_UNIX' || true)"
[ -z "$others" ] || { echo "$others" >&2; fail "a socket that is not a local one"; }
echo "sockets: $(grep -c 'socket(AF_UNIX' "$WORK/sockets") local, no other"
# The real zenity, if it is installed: Open Game shows its window, and Escape there leaves LeanNES as it was.
if command -v zenity >/dev/null; then
  env -u DBUS_SESSION_BUS_ADDRESS -u XDG_CURRENT_DESKTOP XDG_RUNTIME_DIR="$WORK/run" HOME="$WORK" \
    GSK_RENDERER=cairo "$BIN" 2> "$WORK/errors" &
  pid=$!
  wid="$(window '^LeanNES')" || fail "no second start screen within 30 s"
  focus
  key ctrl+o
  box="$(window '^Open a NES Game')" || fail "zenity shows no window"
  xdotool windowfocus --sync "$box"; sleep 1
  xdotool key --clearmodifiers Escape
  for _ in $(seq 50); do
    xdotool search --onlyvisible --name '^Open a NES Game' >/dev/null 2>&1 || break
    sleep 0.2
  done
  xdotool search --onlyvisible --name '^Open a NES Game' >/dev/null 2>&1 && fail "zenity is still there after Escape"
  sleep 0.5; kill -0 "$pid" 2>/dev/null || fail "LeanNES ended with zenity"
  [ "$(xdotool getwindowname "$wid")" = LeanNES ] || fail "the start screen is gone"
  focus
  xdotool key --clearmodifiers ctrl+q
  code=0; wait "$pid" || code=$?; pid=""
  [ "$code" = 0 ] || fail "exit code $code after zenity"
  echo "zenity: opened by Open Game and cancelled"
fi
echo "x11-leannes: PASS"
