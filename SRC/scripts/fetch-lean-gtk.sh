#!/usr/bin/env bash
# Put lean-gtk, the GUI toolkit of SRC/GUI, at its pinned commit into deps/lean-gtk (gitignored).
# SRC/GUI/lakefile.lean requires it from that path; nothing under SRC/LEAN uses it.
#
# Idempotent: a folder already at the pinned commit is left alone. A folder with local changes is
# never touched: the script fails instead.
#
# The default address is SSH, which needs a key. LEAN_GTK_URL names another
# place to fetch from (an https address, or a local clone).
#
# Usage: SRC/scripts/fetch-lean-gtk.sh
set -euo pipefail

# lean-gtk's main of 29 December 2026, after its tag v1.0.0-rc1.
SHA="fedce3246fb3ba755615f753e9ece63f56523535"
URL="${LEAN_GTK_URL:-git@github.com:Beneficial-AI-Foundation/lean-gtk.git}"

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
DIR="$ROOT/deps/lean-gtk"

if [ ! -e "$DIR/.git" ]; then
  if [ -e "$DIR" ]; then
    echo "error: $DIR exists and is not a git checkout" >&2
    exit 1
  fi
  mkdir -p "$DIR"
  git init -q "$DIR"
fi

if [ -n "$(git -C "$DIR" status --porcelain)" ]; then
  echo "error: $DIR has local changes" >&2
  exit 1
fi

if [ "$(git -C "$DIR" rev-parse -q --verify HEAD || true)" != "$SHA" ]; then
  git -C "$DIR" fetch -q --depth 1 "$URL" "$SHA"
  git -C "$DIR" -c advice.detachedHead=false checkout -q "$SHA"
fi

head="$(git -C "$DIR" rev-parse HEAD)"
if [ "$head" != "$SHA" ]; then
  echo "error: $DIR is at $head, expected $SHA" >&2
  exit 1
fi
echo "[fetch-lean-gtk] deps/lean-gtk @ $head"
