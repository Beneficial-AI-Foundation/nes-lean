#!/bin/bash
# Builds, checks and packs the Linux release of LeanNES (the app, and the command-line emulator nes),
# offline and reproducibly.
#   bash SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# DEPS_DIR holds the Tcl and Tk archives named in veriapps-build.toml, as DEPS_DIR/<name>/<file> or
# DEPS_DIR/<file>. Needs gcc, make, python3 and the headers of X11 and Xft (Debian 12: libx11-dev,
# libxft-dev). Tcl/Tk is built in $WORK (default /build): Tcl writes down where it was built, so the
# same folder gives the same bytes. No game is built in or shipped.
set -euo pipefail
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$(cd "$1" && pwd -P); deps=$(cd "$2" && pwd -P)
mkdir -p "$(dirname "$3")"; out=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
work=${WORK:-/build}; jobs=$(nproc)
: "${SOURCE_DATE_EPOCH:=$(git -C "$root" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH
export TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1

unpack() {  # name, file, sha256
    local path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    echo "$3  $path" | sha256sum -c -
    rm -rf "${work:?}/$1"; mkdir -p "$work/$1"
    tar -xf "$path" -C "$work/$1" --strip-components=1
}
unpack tcl tcl9.0.4-src.tar.gz d0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea
unpack tk tk9.0.4-src.tar.gz d7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4

rm -rf "$work/tcl/pkgs/"* "$work/tcltk"   # the extra packages in the Tcl archive are not used
# --disable-rpath: otherwise both libraries keep $work/tcltk/lib as a place to look for libraries.
(cd "$work/tcl/unix"
 ./configure --prefix="$work/tcltk" --disable-zipfs --without-system-libtommath --disable-rpath
 make -j"$jobs"; make install-binaries install-libraries install-headers)
(cd "$work/tk/unix"
 ./configure --prefix="$work/tcltk" --with-tcl="$work/tcltk/lib" --disable-zipfs --enable-xft --disable-xss --disable-rpath
 make -j"$jobs"; make install-binaries install-libraries install-headers)
mkdir -p "$work/tcltk/licenses"
cp "$work/tcl/license.terms" "$work/tcltk/licenses/Tcl-license.txt"
cp "$work/tk/license.terms" "$work/tcltk/licenses/Tk-license.txt"

python3 "$root/SRC/packaging/package.py" --toolchain "$lean" --tcltk "$work/tcltk" --out "$out"
sha256sum "$out"
