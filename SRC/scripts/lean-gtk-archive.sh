#!/usr/bin/env bash
# Write the archive of lean-gtk that veriapps-build.toml names into a folder, from deps/lean-gtk, which it
# fetches if it is not there (SRC/scripts/fetch-lean-gtk.sh). The release scripts check its SHA-256.
#
# Usage: SRC/scripts/lean-gtk-archive.sh <folder>
set -euo pipefail
[ $# -eq 1 ] && [ -d "$1" ] || { sed -n 's/^# \(Usage: .*\)/\1/p' "$0" >&2; exit 2; }

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
bash "$ROOT/SRC/scripts/fetch-lean-gtk.sh"
sha="$(git -C "$ROOT/deps/lean-gtk" rev-parse HEAD)"
file="$1/lean-gtk-${sha:0:7}.tar"
grep -q "\"$(basename "$file")\"" "$ROOT/veriapps-build.toml" || { echo "veriapps-build.toml names another archive" >&2; exit 1; }
git -C "$ROOT/deps/lean-gtk" -c core.autocrlf=false archive --format=tar --prefix="lean-gtk-$sha/" -o "$(cd "$1" && pwd)/$(basename "$file")" "$sha"
echo "$file"
