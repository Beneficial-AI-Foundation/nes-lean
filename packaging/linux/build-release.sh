#!/bin/sh
# Builds, self-checks and packs the Linux release archive of nes-lean (docs/release.md).
#
#   packaging/linux/build-release.sh LEAN_PREFIX BATTERIES_SRC SDL3_PREFIX SDL3_SRC OUT_ARCHIVE
#
# LEAN_PREFIX    the Lean toolchain (bin/lake, bin/lean), e.g. /opt/lean on VeriLib
# BATTERIES_SRC  the unpacked source of the one Lake dependency, `batteries`, at the revision
#                pinned in lake-manifest.json; Lake uses it instead of cloning
# SDL3_PREFIX    the SDL3 install prefix (lib/pkgconfig/sdl3.pc, lib/libSDL3.so*)
# SDL3_SRC       the unpacked SDL3 source tree (for its LICENSE.txt)
# OUT_ARCHIVE    the .tar.gz to write
#
# Run from the repository root. Needs no network: the Lake dependency comes from
# BATTERIES_SRC through `.lake/package-overrides.json`, which Lake reads on top of the
# manifest. The archive is packed deterministically from SOURCE_DATE_EPOCH (sorted names,
# fixed owner, mtime and modes, gzip -n), so two builds of one commit give the same bytes.
set -eu

[ $# -eq 5 ] || { echo "usage: $0 LEAN_PREFIX BATTERIES_SRC SDL3_PREFIX SDL3_SRC OUT_ARCHIVE" >&2; exit 2; }
lean=$1 batteries=$2 sdl3=$3 sdl3src=$4 out=$5
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"

export PATH="$lean/bin:$PATH"
# Set before the first `lake` call: the lakefile computes nes-play's SDL3 link flags with
# pkg-config when it is elaborated, and Lake caches that elaboration.
export PKG_CONFIG_PATH="$sdl3/lib/pkgconfig"
pkg-config --exists sdl3 || { echo "SDL3 not found under $sdl3/lib/pkgconfig" >&2; exit 1; }

# 0. The Lake dependency from the pinned source, not the network: a path entry in
#    `.lake/package-overrides.json` replaces the manifest's git entry for `batteries`. Were it
#    ignored, Lake would try to clone, which fails loudly in the offline builder.
[ -f "$batteries/lakefile.toml" ] || { echo "no batteries package at $batteries" >&2; exit 1; }
batteries=$(cd "$batteries" && pwd)
mkdir -p .lake
printf '{"version": "1.3.0",\n "packages": [{"type": "path", "name": "batteries", "dir": "%s", "inherited": false, "scope": "", "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json"}]}\n' "$batteries" > .lake/package-overrides.json

# 1. Proof hygiene, as in CI: no `sorry` and no `native_decide` under Nes/.
if grep -rn "sorry" Nes/; then echo "'sorry' found under Nes/" >&2; exit 1; fi
if grep -rnw "native_decide" Nes/; then echo "'native_decide' found under Nes/" >&2; exit 1; fi

# 2. Build the library and the headless `nes`, then the live player `nes-play`.
lake build
lake build nes-play

# 3. Self-checks. Building the `Test` driver runs the axiom check of every registered theorem
#    (Test/Axioms.lean); the suites that need the third-party test data (nestest, blargg ROMs,
#    SingleStepTests) are not in the repository and report "skipped" offline; the rest run.
lake test

# 4. Stage. The launcher points nes-play at the bundled SDL3.
dist=dist/nes-lean
rm -rf dist
mkdir -p "$dist/bin" "$dist/lib"
cp .lake/build/bin/nes .lake/build/bin/nes-play "$dist/bin/"
for f in "$sdl3"/lib/libSDL3.so*; do
  [ -e "$f" ] && cp -P "$f" "$dist/lib/"
done
cp packaging/linux/nes-play "$dist/nes-play"
cp packaging/linux/README.txt "$dist/README.txt"
cp LICENSE "$dist/LICENSE"
cp "$sdl3src/LICENSE.txt" "$dist/LICENSE-SDL3.txt"
chmod 0755 "$dist/nes-play" "$dist/bin/nes" "$dist/bin/nes-play"

# 5. Pack deterministically.
(cd dist && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - nes-lean) | gzip -n -9 > "$out"
echo "wrote $out"
