#!/usr/bin/env bash
# Build LeanNES with its native Mac window:
#
#   [LEANNES_COMPAT=FOLDER] bash SRC/GUI/macos-build.sh [OUTPUT]
#
# OUTPUT is the program, by default SRC/GUI/.lake/build/macos/leannes. Needs a Mac with Apple's Command
# Line Tools and deps/lean-gtk (SRC/scripts/fetch-lean-gtk.sh). Works from any folder.
#
# LEANNES_COMPAT, for a release: the folder with libgmp.a and libuv.a for macOS 14, used instead of Lean's own.
#
# Lake does the work: the target leannes-mac of lakefile.lean links lean-gtk's AppKit worker as
# lean-gtk's scripts/macos-lean.sh --driver does. This script checks what is needed and the result.
# To check the program in a window: OUTPUT --check-window FOLDER [GAME.nes] (see GUI/MacRun.lean).
set -euo pipefail

fail() { echo "macos-build: $1" >&2; exit 1; }

gui="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ $# -le 1 && "${1:-}" != -* ]] || { echo "usage: $0 [OUTPUT]" >&2; exit 2; }
output="${1:-$gui/.lake/build/macos/leannes}"
[[ ! -d "$output" ]] || fail "$output is a folder"

[[ "$(uname -s)" == Darwin ]] || fail "needs macOS"
sdk="$(xcrun --sdk macosx --show-sdk-path 2>/dev/null)" && [[ -d "$sdk/System/Library/Frameworks" ]] ||
  fail "no macOS SDK: install Apple's Command Line Tools with xcode-select --install"
[[ -f "$gui/../../deps/lean-gtk/c/macos/lgtk_appkit.m" ]] ||
  fail "no lean-gtk: run bash SRC/scripts/fetch-lean-gtk.sh"

compat=()
[[ -z "${LEANNES_COMPAT:-}" ]] || compat=(-R -K "compat=$LEANNES_COMPAT")
(cd "$gui" && lake ${compat[@]+"${compat[@]}"} build leannes-mac)
mkdir -p "$(dirname "$output")"
# A new file, not new bytes in the old one: macOS remembers the signature of a file it has run.
rm -f "$output"
cp "$gui/.lake/build/bin/leannes-mac" "$output"

# Nothing but the system's own libraries, and the oldest macOS it is linked for.
others="$(otool -L "$output" | tail -n +2 | grep -v -e '^[[:space:]]/usr/lib/' -e '^[[:space:]]/System/Library/' || true)"
[[ -z "$others" ]] || fail "the program needs libraries that are not part of macOS: $others"
codesign --verify "$output" || fail "the program's signature is not valid"
echo "macos-build: $output"
vtool -show-build "$output" | grep -e minos -e sdk
