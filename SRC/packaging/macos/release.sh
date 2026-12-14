#!/bin/bash
# nes-lean (the headless emulator `nes`) release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# The project has no Lake dependencies, so <deps_dir> is unused (kept for the recipe's calling
# convention). No ROM is built in or shipped.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
LEAN_VERSION=$(sed -e 's/.*:v//' "$ROOT/SRC/LEAN/lean-toolchain" | tr -d '[:space:]')
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$LEAN_VERSION}
OUTPUT=nes-lean-macos-arm64.zip
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q "version $LEAN_VERSION," || fail "$TOOLCHAIN is not Lean $LEAN_VERSION"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX
WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT

# No `sorry` and no `native_decide` anywhere in the Lean sources (as in CI). The VeriApps Challenge
# (SPEC/Challenge.lean, SPEC/Challenge/) states its claims `:= sorry` by design and is not part of
# any library; the sorry scan skips it.
if grep -rn --exclude=Challenge.lean --exclude-dir=Challenge "sorry" "$ROOT/SRC/LEAN/CODE" "$ROOT/SRC/LEAN/SPEC" "$ROOT/SRC/LEAN/PROOF"; then fail "'sorry' found in the Lean sources"; fi
if grep -rnw "native_decide" "$ROOT/SRC/LEAN/CODE" "$ROOT/SRC/LEAN/SPEC" "$ROOT/SRC/LEAN/PROOF"; then fail "'native_decide' found in the Lean sources"; fi

# Build CODE, SPEC and PROOF (every proof is checked) and the executable; fail on a sorry.
cd "$ROOT/SRC/LEAN"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build nes
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" NesProofs PROOF.NesProofs
# The test driver (also the axiom check of Test/Axioms.lean). Suites whose third-party data is not
# in the repository report "skipped" offline; CI runs them.
lake test

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/nes-lean"; mkdir -p "$STAGE/bin"
cp .lake/build/bin/nes "$STAGE/bin/"
strip -S "$STAGE/bin/nes"
codesign --force --sign - "$STAGE/bin/nes"
otool -l "$STAGE/bin/nes" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "does not target macOS 14.0"
cp "$ROOT/LICENSE" "$STAGE/LICENSE"
cp "$ROOT/SRC/packaging/macos/README.txt" "$STAGE/README.txt"
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
