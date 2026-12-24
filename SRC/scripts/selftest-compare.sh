#!/usr/bin/env bash
# The same game in the lean-gtk app, in the Tcl/Tk app and in the command-line emulator: after so many
# frames all must show the same picture, and both apps must report the same sound (GUI_PLAN.md section 5,
# gate condition 3; task W3.4). Runs nes15 and the test program that package.py uses, 600 frames each.
#
# Usage: SRC/scripts/selftest-compare.sh <leannes> <nes> [<LeanNES of the Tcl/Tk app>]
#   leannes  SRC/GUI/.lake/build/bin/leannes, or the program that SRC/GUI/macos-build.sh makes
#   nes      SRC/LEAN/.lake/build/bin/nes
# Without the third program that comparison is left out, and the last line says so.
# Needs python3 and nes15 (`bash SRC/scripts/fetch-testdata.sh --no-harte`). Opens no window.
set -euo pipefail
[ $# -ge 2 ] && [ $# -le 3 ] || { sed -n 's/^# \(Usage: .*\)/\1/p' "$0" >&2; exit 2; }

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
ROM="$ROOT/SRC/LEAN/testdata/nes-test-roms/nes15-1.0.0/nes15-NTSC.nes"
FRAMES=600
[ -f "$ROM" ] || { echo "selftest-compare: no $ROM (run SRC/scripts/fetch-testdata.sh --no-harte)" >&2; exit 2; }
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

cp "$ROM" "$WORK/nes15.nes"
PYTHONDONTWRITEBYTECODE=1 python3 - "$ROOT/SRC/packaging" "$WORK/release.nes" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
import package
open(sys.argv[2], "wb").write(package.test_program())
PY

for game in nes15 release; do
  "$2" run "$WORK/$game.nes" --frames "$FRAMES" --ppm "$WORK/$game.nes.ppm" > /dev/null
  "$1" --selftest "$WORK/$game.nes" "$FRAMES" "$WORK/$game.gtk.ppm" > "$WORK/$game.gtk.txt"
  cmp "$WORK/$game.nes.ppm" "$WORK/$game.gtk.ppm"
  echo "$game: leannes and nes show the same picture; $(cat "$WORK/$game.gtk.txt")"
  if [ $# = 3 ]; then
    "$3" --selftest "$WORK/$game.nes" "$FRAMES" "$WORK/$game.tk.ppm" > "$WORK/$game.tk.txt"
    cmp "$WORK/$game.nes.ppm" "$WORK/$game.tk.ppm"
    diff "$WORK/$game.gtk.txt" "$WORK/$game.tk.txt"
    echo "$game: the Tcl/Tk app shows the same picture and makes as much sound"
  fi
done
[ $# = 3 ] && echo "selftest-compare: PASS" || echo "selftest-compare: PASS (without the Tcl/Tk app)"
