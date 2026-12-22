#!/usr/bin/env bash
# Check that `leannes-hello` shows its 256x240 test picture in an X11 window (the exit criterion
# of phase W1 in GUI_PLAN.md, section 6).
#
# The check runs on a private X server (Xvfb), never on the display of the session. It starts the
# program, finds its window by name, compares a screenshot of the window with the expected test
# picture pixel by pixel (compare-hello.py), asks the window to close and expects exit code 0,
# then runs `leannes-hello --seconds 1`.
#
# Usage: SRC/GUI/scripts/x11-hello.sh [path to leannes-hello]
#   default: SRC/GUI/.lake/build/bin/leannes-hello (build it first: `lake build` in SRC/GUI)
# Needs: xvfb-run, xdotool, xwininfo, xprop, ImageMagick's `import`, python3 with libX11.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BIN="${1:-$HERE/../.lake/build/bin/leannes-hello}"

if [ "${X11_HELLO_INNER:-}" != 1 ]; then
  for tool in xvfb-run xdotool xwininfo xprop import python3; do
    command -v "$tool" >/dev/null || { echo "x11-hello: $tool is not installed" >&2; exit 2; }
  done
  [ -x "$BIN" ] || { echo "x11-hello: no program at $BIN (run lake build in SRC/GUI)" >&2; exit 2; }
  BIN="$(cd "$(dirname "$BIN")" && pwd)/$(basename "$BIN")"
  X11_HELLO_INNER=1 exec xvfb-run -a -s "-screen 0 1024x768x24" bash "${BASH_SOURCE[0]}" "$BIN"
fi

WORK="$(mktemp -d)"
pid=""
cleanup() {
  [ -n "$pid" ] && kill "$pid" 2>/dev/null || true
  rm -rf "$WORK"
}
trap cleanup EXIT

echo "display: $DISPLAY"
"$BIN" &
pid=$!
wid="$(timeout 20 xdotool search --sync --onlyvisible --name '^LeanNES hello$' | head -1)"
[ -n "$wid" ] || { echo "x11-hello: no window named \"LeanNES hello\" within 20 s"; exit 1; }
echo "window id: $wid"
echo "window name: $(xdotool getwindowname "$wid")"
echo "geometry: $(xdotool getwindowgeometry --shell "$wid" | tr '\n' ' ')"
xwininfo -id "$wid" | grep -E 'Width|Height|Depth|Map State' | sed 's/^ */xwininfo: /'

# The window can be on screen before its first picture arrives: take screenshots until one is
# the test picture, for at most ten seconds.
ok=0
for i in $(seq 1 100); do
  import -silent -window "$wid" -depth 8 "rgb:$WORK/shot.rgb"
  if python3 -I "$HERE/compare-hello.py" "$WORK/shot.rgb" > "$WORK/compare.out" 2>&1; then ok=1; break; fi
  sleep 0.1
done
echo "screenshots taken: $i"
cat "$WORK/compare.out"
[ "$ok" = 1 ] || { echo "x11-hello: FAIL, no screenshot was the test picture"; exit 1; }

kill -0 "$pid" || { echo "x11-hello: FAIL, the program ended by itself"; exit 1; }
python3 -I "$HERE/wm-delete.py" "$wid"
code=0
wait "$pid" || code=$?
pid=""
echo "exit code after the close request: $code"
[ "$code" = 0 ] || { echo "x11-hello: FAIL, exit code $code after the close request"; exit 1; }

code=0
said="$("$BIN" --seconds 1)" || code=$?
echo "$said"
echo "exit code of --seconds 1: $code"
[ "$code" = 0 ] || { echo "x11-hello: FAIL, --seconds 1 ended with code $code"; exit 1; }
echo "x11-hello: PASS"
