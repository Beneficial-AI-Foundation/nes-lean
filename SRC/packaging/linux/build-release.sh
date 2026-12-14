#!/bin/sh
# Builds, checks and packs the Linux release of nes-lean (the headless emulator `nes`), offline
# and reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# The project has no Lake dependencies, so DEPS_DIR is unused (kept for the standard interface).
# No ROM is built in or shipped: the archive holds the program, its licence and a README.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 deps=$2 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 0. No `sorry` and no `native_decide` anywhere in the Lean sources (as in CI). The VeriApps
#    Challenge (SPEC/Challenge.lean, SPEC/Challenge/) states its claims `:= sorry` by design and
#    is not part of any library; the sorry scan skips it.
if grep -rn --exclude=Challenge.lean --exclude-dir=Challenge "sorry" "$root/SRC/LEAN/CODE" "$root/SRC/LEAN/SPEC" "$root/SRC/LEAN/PROOF"; then
  echo "'sorry' found in the Lean sources" >&2; exit 1
fi
if grep -rnw "native_decide" "$root/SRC/LEAN/CODE" "$root/SRC/LEAN/SPEC" "$root/SRC/LEAN/PROOF"; then
  echo "'native_decide' found in the Lean sources" >&2; exit 1
fi

# 1. Build the libraries (CODE, SPEC, PROOF: every proof) and the executable. Lean reports every
#    sorry as "declaration uses 'sorry'"; fail on it.
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build nes
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: the axiom audit of specs.csv, then the test driver (which also runs the axiom check
#    of Test/Axioms.lean). Suites whose third-party data (nestest, blargg ROMs, SingleStepTests;
#    SRC/scripts/fetch-testdata.sh) is not in the repository report "skipped" offline; CI runs them.
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" NesProofs PROOF.NesProofs
lake test

# 3. Stage.
dist="$work/dist/nes-lean"
mkdir -p "$dist/bin"
cp .lake/build/bin/nes "$dist/bin/"
strip "$dist/bin/nes"
cp "$root/LICENSE" "$dist/LICENSE"
cp "$root/SRC/packaging/linux/README.txt" "$dist/README.txt"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - nes-lean) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
