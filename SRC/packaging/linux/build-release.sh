#!/bin/bash
# Builds, checks and packs the Linux release of LeanNES (the app, and the command-line emulator nes),
# offline and reproducibly.
#   bash SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# DEPS_DIR holds the archive of lean-gtk named in veriapps-build.toml, as DEPS_DIR/lean-gtk/<file> or
# DEPS_DIR/<file>. Needs gcc with the headers of the C library, and python3. No game is built in or shipped.
set -euo pipefail
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$(cd "$1" && pwd -P); deps=$(cd "$2" && pwd -P)
mkdir -p "$(dirname "$3")"; out=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
: "${SOURCE_DATE_EPOCH:=$(git -C "$root" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH
export TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1

work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
file=lean-gtk-fef55fd.tar
path=$deps/lean-gtk/$file; [ -f "$path" ] || path=$deps/$file
echo "0660be044210345eb5339fe1d4698a50ec8cb1a2d2ed82a4c8559c6a82621505  $path" | sha256sum -c -
tar -xf "$path" -C "$work" --strip-components=1

# lean-gtk goes where SRC/GUI looks for it. A copy that is already there is used only if it is the same.
gtk=$root/deps/lean-gtk
if [ -e "$gtk" ]; then
    diff -r -q -x .git -x .lake "$work" "$gtk" || { echo "$gtk is not the pinned lean-gtk" >&2; exit 1; }
else
    mkdir -p "$gtk"; cp -R "$work/." "$gtk/"
fi

python3 "$root/SRC/packaging/package.py" --toolchain "$lean" --out "$out"
sha256sum "$out"
