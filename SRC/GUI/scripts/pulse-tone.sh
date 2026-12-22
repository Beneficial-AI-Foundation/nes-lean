#!/usr/bin/env bash
# Check that the sound of SRC/GUI reaches a sound server unchanged: `leannes-hello --tone` plays one
# second of a tone, and the server must have received exactly its 88 200 bytes, in one piece.
#
# The server is a private PulseAudio that writes its sound into a pipe, started by lean-gtk's
# scripts/with-pulse.sh: no sound is heard and the computer's own server is not used. Without PulseAudio
# that script fetches it with apt-get into a cache and installs nothing (LGTK_PULSE_ROOT names another
# cache). It ends with exit code 77 when there is no server to run.
#
# Usage: SRC/GUI/scripts/pulse-tone.sh [path to leannes-hello]
#   default: SRC/GUI/.lake/build/bin/leannes-hello (build it first: `lake build` in SRC/GUI)
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bin="${1:-$here/../.lake/build/bin/leannes-hello}"
with_pulse="$here/../../../deps/lean-gtk/scripts/with-pulse.sh"
[[ -x "$bin" ]] || { echo "pulse-tone: no program at $bin: run lake build in SRC/GUI" >&2; exit 1; }
[[ -f "$with_pulse" ]] || { echo "pulse-tone: no lean-gtk: run bash SRC/scripts/fetch-lean-gtk.sh" >&2; exit 1; }

# With no server at all the program must say so and end well.
silent="$(env -u XDG_RUNTIME_DIR PULSE_SERVER=unix:/nonexistent/native "$bin" --tone 2>&1)" ||
  { echo "pulse-tone: without a server the program failed: $silent" >&2; exit 1; }
grep -q "no sound device" <<<"$silent" || { echo "pulse-tone: without a server it said: $silent" >&2; exit 1; }

bash "$with_pulse" --server pulse --default-sink cap python3 -I "$here/pulse-tone.py" "$bin"
