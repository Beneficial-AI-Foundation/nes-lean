#!/usr/bin/env python3
"""Check the proofs, build LeanNES and the command-line emulator nes, test them, put the app together and
pack it. One script for all three systems. The window is
that of SRC/GUI, made with lean-gtk, which must be in deps/lean-gtk. linux/build-release.sh, macos/release.sh and
windows/release.ps1 prepare the pinned sources and call it.

    python3 SRC/packaging/package.py --toolchain LEAN --out FILE                    Linux
    python3 SRC/packaging/package.py --toolchain LEAN --out FILE --compat DIR       macOS
    python3 SRC/packaging/package.py --toolchain LEAN --out FILE --sysroot DIR      Windows

LEAN is the Lean toolchain. Linux also needs a C compiler, named cc.
macOS needs --compat: libgmp.a and libuv.a for macOS 14, with licence texts in licenses/; and Apple's Command
Line Tools. Windows needs --sysroot: the MSYS2 CLANG64 folder with clang and the C headers.

The same inputs give the same bytes: sorted names, one time for all files (SOURCE_DATE_EPOCH), no build paths.
No game is built in or shipped. The test at the end runs a small test program that this script writes
(it fills the screen with one colour and plays one tone), through the app and through nes, and compares them.
"""
import argparse
import gzip
import importlib.util
import os
import plistlib
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "SRC" / "LEAN"
GUI = ROOT / "SRC" / "GUI"
LEAN_GTK = ROOT / "deps" / "lean-gtk"
BUILD = ROOT / "build"
SYSTEM = {"darwin": "macos", "win32": "windows"}.get(sys.platform, "linux")
EXE = ".exe" if SYSTEM == "windows" else ""
# The C library and the dynamic linker, which every Linux has.
LINUX_LIBRARIES = {"libc.so.6", "libm.so.6", "libdl.so.2", "libpthread.so.0", "librt.so.1", "ld-linux-x86-64.so.2",
                   "ld-linux-aarch64.so.1"}
# Libraries that Windows itself has (Windows 10 1903 or later). Everything else must be in the package.
WINDOWS_LIBRARIES = {name + ".dll" for name in """kernel32 user32 gdi32 advapi32 shell32 ole32 oleaut32 comdlg32
    comctl32 imm32 netapi32 userenv ws2_32 psapi iphlpapi dbghelp crypt32 bcrypt ucrtbase icu uxtheme
    version""".split()} | {"winspool.drv"}

# What is in the app and is not ours or Lean's: lean-gtk, the six fonts it embeds, and what the tables
# compiled into it are made from. The name in the app, and the text below deps/lean-gtk.
LEAN_GTK_LICENSES = {
    "lean-gtk-LICENSE.txt": "LICENSE",
    "Inter-font-OFL.txt": "assets/fonts/Inter-OFL.txt",
    "JetBrainsMono-font-OFL.txt": "assets/fonts/JetBrainsMono-OFL.txt",
    "Lucide-icons-LICENSE.txt": "assets/icons/LICENSE",
    "Unicode-data-LICENSE.txt": "assets/unicode/LICENSE",
    "X11-keysyms-LICENSE.txt": "assets/x11/LICENSE",
    "libX11-Compose-COPYING.txt": "assets/compose/COPYING"}


def run(*command, **options):
    print("+", " ".join(map(str, command)), flush=True)
    subprocess.run([str(part) for part in command], check=True, **options)


def output(*command, **options):
    return subprocess.run([str(part) for part in command], check=True, capture_output=True, text=True,
                          **options).stdout


def version():
    """The version, which must be the same wherever it is written."""
    found = {re.search(pattern, path.read_text(encoding="utf-8")).group(1) for path, pattern in [
        (LEAN / "lakefile.lean", r'version := v!"([^"]+)"'),
        (LEAN / "CODE/Main.lean", r'def version : String := "([^"]+)"'),
        (GUI / "GUI/Main.lean", r'def version : String := "([^"]+)"')]}
    if len(found) != 1:
        sys.exit(f"different versions: {sorted(found)}")
    return found.pop()


def check_sources():
    """No sorry and no native_decide in CODE, SPEC and PROOF (as in CI). The VeriApps Challenge
    (SPEC/Challenge.lean, SPEC/Challenge/) states its claims with sorry by design and is skipped."""
    for layer in ("CODE", "SPEC", "PROOF"):
        for path in sorted((LEAN / layer).rglob("*")):
            if not path.is_file():
                continue
            relative = path.relative_to(LEAN).as_posix()
            text = path.read_text(encoding="utf-8", errors="replace")
            challenge = relative == "SPEC/Challenge.lean" or relative.startswith("SPEC/Challenge/")
            if not challenge and "sorry" in text:
                sys.exit(f"'sorry' found in {relative}")
            if re.search(r"\bnative_decide\b", text):
                sys.exit(f"'native_decide' found in {relative}")


def check_proofs(toolchain):
    """Build CODE, SPEC and PROOF (every proof is checked), nes and Play.Core; audit the axioms of specs.csv;
    run the test driver. Suites whose third-party data is not in the repository report "skipped" offline."""
    lake = toolchain / "bin" / ("lake" + EXE)
    environment = dict(os.environ, PATH=str(toolchain / "bin") + os.pathsep + os.environ["PATH"])
    print("+ lake build", flush=True)
    built = subprocess.run([str(lake), "build"], cwd=LEAN, env=environment, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    print(built.stdout + built.stderr, flush=True)
    if built.returncode != 0:
        sys.exit("lake build failed")
    if "declaration uses 'sorry'" in built.stdout + built.stderr:
        sys.exit("sorry in the build")
    run(lake, "build", "nes", "PlayCore", cwd=LEAN, env=environment)
    run(sys.executable, ROOT / "SRC/packaging/check_axioms.py", ROOT / "specs.csv", "NesProofs", "PROOF.NesProofs",
        cwd=LEAN, env=environment)
    run(lake, "test", cwd=LEAN, env=environment)


def prepare_lean_gtk():
    """Before the long checks: whether lean-gtk is there, and on macOS nes for macOS 14."""
    missing = [text for text in ("lakefile.lean", *LEAN_GTK_LICENSES.values())
               if not (LEAN_GTK / text).is_file()]
    if missing:
        sys.exit(f"deps/lean-gtk is missing or not complete (no {missing[0]}); "
                 "run bash SRC/scripts/fetch-lean-gtk.sh")
    if SYSTEM != "macos":
        return
    os.environ["MACOSX_DEPLOYMENT_TARGET"] = "14.0"
    # Lake does not see that the target has changed: it keeps a nes linked for another macOS.
    nes = LEAN / ".lake/build/bin/nes"
    if nes.exists() and "minos 14.0" not in output("/usr/bin/otool", "-l", nes):
        nes.unlink()


def without_header_path(options, program):
    """lean-gtk compiles C files that put the path of lean.h, in the toolchain's folder, into the program. It is
    written as lean/lean.h, with zeros up to the old length."""
    path = str(options.toolchain / "include/lean/lean.h").encode()
    program.write_bytes(program.read_bytes().replace(path, b"lean/lean.h".ljust(len(path), b"\0")))


def build_window(options, program, number):
    """The window of SRC/GUI. Lake builds it; on macOS with the script that also builds it for developers."""
    environment = dict(os.environ, PATH=str(options.toolchain / "bin") + os.pathsep + os.environ["PATH"])
    if SYSTEM == "macos":
        # The script checks the program's signature, which codesign refuses for a program inside an app that is not
        # signed yet. The app is signed after this.
        built = BUILD / "leannes-mac"
        run("/bin/bash", GUI / "macos-build.sh", built, env=dict(environment, LEANNES_COMPAT=str(options.compat)))
        without_header_path(options, built)
        shutil.move(built, program)
        return
    if SYSTEM == "windows":
        environment["LGTK_CLANG64"] = options.sysroot.as_posix()
    run(options.toolchain / "bin" / ("lake" + EXE), "build", "leannes", cwd=GUI, env=environment)
    built = GUI / ".lake/build/bin" / ("leannes" + EXE)
    if SYSTEM == "windows":
        windows_program(built, program, number)
        return
    shutil.copy(built, program)
    run("strip", program)
    without_header_path(options, program)
    for folder in (ROOT, options.toolchain):
        if str(folder).encode() + b"/" in program.read_bytes():
            sys.exit(f"{program.name} names the folder {folder} of this computer")


def windows_program(built, program, number):
    """lean-gtk's own tool makes the program for Windows: no console, a manifest, the version and the icon. The
    manifest also asks for UTF-8, so that a game file with any name can be given as an argument."""
    spec = importlib.util.spec_from_file_location("win_program", LEAN_GTK / "scripts/win-program.py")
    tool = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tool)
    manifest = tool.manifest

    def with_utf8(name):
        end = b"</windowsSettings>"
        text = manifest(name)
        if text.count(end) != 1:
            sys.exit("lean-gtk's manifest for Windows has changed")
        return text.replace(end, b'<activeCodePage xmlns="http://schemas.microsoft.com/SMI/2019/WindowsSettings">'
                                 b"UTF-8</activeCodePage>" + end)
    tool.manifest = with_utf8
    arguments, sys.argv = sys.argv, ["win-program", str(built), str(program), "--name", "LeanNES", "--version", number,
                                     "--icon", str(ROOT / "assets/icon/leannes.ico")]
    try:
        tool.main()
    finally:
        sys.argv = arguments


def copy_command_line(folder):
    """nes, the command-line emulator (nes run <game>), next to the app."""
    target = folder / ("nes" + EXE)
    shutil.copy(LEAN / ".lake/build/bin" / ("nes" + EXE), target)
    if SYSTEM == "linux":
        run("strip", target)
    elif SYSTEM == "macos":
        run("/usr/bin/strip", "-S", target)
    return target


def copy_licenses(options, folder):
    folder.mkdir(parents=True)
    shutil.copy(ROOT / "LICENSE", folder / "LeanNES-LICENSE.txt")
    shutil.copy(options.toolchain / "LICENSE", folder / "Lean-LICENSE.txt")
    # Also covers GMP and other libraries that come with Lean, but does not name libuv.
    shutil.copy(options.toolchain / "LICENSES", folder / "Lean-libraries-LICENSES.txt")
    for name, text in LEAN_GTK_LICENSES.items():
        shutil.copy(LEAN_GTK / text, folder / name)
    texts = []
    if SYSTEM == "macos":
        texts = sorted((options.compat / "licenses").iterdir())
    if SYSTEM == "windows":
        texts = sorted(p for p in (options.sysroot / "share/licenses/crt").iterdir() if p.is_file())
    for text in texts:
        shutil.copy(text, folder / (text.name if text.suffix == ".txt" else text.name + ".txt"))


def imports(path):
    """The libraries a Windows program or library asks for."""
    import struct
    data = path.read_bytes()
    pe = struct.unpack_from("<I", data, 0x3C)[0]
    count, size = struct.unpack_from("<H", data, pe + 6)[0], struct.unpack_from("<H", data, pe + 20)[0]
    table = [struct.unpack_from("<IIII", data, pe + 24 + size + 40 * i + 8) for i in range(count)]

    def offset(address):
        return next(raw + address - start for length, start, raw_length, raw in table
                    if start <= address < start + max(length, raw_length))
    entry, names = offset(struct.unpack_from("<I", data, pe + 24 + 120)[0]), []
    while any(data[entry:entry + 20]):
        start = offset(struct.unpack_from("<I", data, entry + 12)[0])
        names.append(data[start:data.index(b"\0", start)].decode("ascii").lower())
        entry += 20
    return names


def stage_linux(options, number):
    tree = BUILD / "LeanNES"
    for folder in ("bin", "share/applications", "share/icons/hicolor/512x512/apps"):
        (tree / folder).mkdir(parents=True)
    build_window(options, tree / "bin/leannes", number)
    nes = copy_command_line(tree / "bin")
    for name in ("leannes", "nes"):
        asked = output("readelf", "-d", tree / "bin" / name)
        if "PATH)" in asked:  # (RPATH) or (RUNPATH)
            sys.exit(f"{name} has a library search path of its own")
        extra = set(re.findall(r"\(NEEDED\).*\[(.+)\]", asked)) - LINUX_LIBRARIES
        if extra:
            sys.exit(f"{name} needs libraries that are not part of every Linux: {', '.join(sorted(extra))}")
    # Named after the package (nes-lean), as the .deb installs them; the command is leannes.
    shutil.copy(ROOT / "SRC/packaging/linux/nes-lean.desktop", tree / "share/applications")
    shutil.copy(ROOT / "assets/icon/leannes.png", tree / "share/icons/hicolor/512x512/apps/nes-lean.png")
    shutil.copy(ROOT / "SRC/packaging/linux/README.txt", tree / "README.txt")
    copy_licenses(options, tree / "share/licenses/leannes")
    return tree, tree / "bin/leannes", nes


def stage_windows(options, number):
    tree = BUILD / "LeanNES"
    tree.mkdir(parents=True)
    build_window(options, tree / "LeanNES.exe", number)
    nes = copy_command_line(tree)
    shutil.copy(ROOT / "SRC/packaging/windows/README.txt", tree / "README.txt")
    copy_licenses(options, tree / "licenses")
    for name in ("LeanNES.exe", "nes.exe"):
        missing = [n for n in imports(tree / name) if n not in WINDOWS_LIBRARIES and not n.startswith("api-ms-win-")
                   and not (tree / n).exists()]
        if missing:
            sys.exit(f"{name} needs libraries that are not in the package: {', '.join(missing)}")
    return tree, tree / "LeanNES.exe", nes


def stage_macos(options, number):
    """LeanNES.app."""
    tree = BUILD / "LeanNES.app"
    contents = tree / "Contents"
    for folder in ("MacOS", "Resources"):
        (contents / folder).mkdir(parents=True)
    build_window(options, contents / "MacOS/LeanNES", number)
    nes = copy_command_line(contents / "MacOS")
    copy_licenses(options, contents / "Resources/Licenses")
    shutil.copy(ROOT / "assets/icon/leannes.icns", contents / "Resources")
    shutil.copy(ROOT / "SRC/packaging/macos/README.txt", contents / "Resources")
    # The app does not claim .nes files: lean-gtk has no open-file event yet (Q25 in PROGRESS.md), and macOS
    # answers a game dropped on the icon with an error box. LSUIElement: lean-gtk's main ends the program when
    # macOS refuses to make it a normal app, which macOS does for one that is a normal app already. So it is
    # started as an app without a Dock icon, and lean-gtk makes it a normal one at once.
    with (contents / "Info.plist").open("wb") as file:
        plistlib.dump({
            "CFBundleDevelopmentRegion": "en", "CFBundleDisplayName": "LeanNES", "CFBundleExecutable": "LeanNES",
            "CFBundleIconFile": "leannes.icns", "CFBundleIdentifier": "org.baif.leannes",
            "CFBundleInfoDictionaryVersion": "6.0", "CFBundleName": "LeanNES", "CFBundlePackageType": "APPL",
            "CFBundleShortVersionString": number, "CFBundleVersion": number,
            "LSUIElement": True,
            "LSApplicationCategoryType": "public.app-category.games", "LSMinimumSystemVersion": "14.0",
            "NSHighResolutionCapable": True,
            "NSHumanReadableCopyright": "MIT licence. (c) 2026 Beneficial AI Foundation."}, file)
    for path in (nes, tree):
        run("/usr/bin/codesign", "--force", "--sign", "-", path)
    run("/usr/bin/codesign", "--verify", "--deep", "--strict", tree)
    for program in (contents / "MacOS/LeanNES", nes):
        asked = output("/usr/bin/otool", "-L", program).splitlines()[1:]
        if any(not re.match(r"\s*(/usr/lib/|/System/Library/)", line) for line in asked):
            sys.exit(f"{program.name} asks for libraries that are not in the app:\n" + "\n".join(asked))
        if "minos 14.0" not in output("/usr/bin/otool", "-l", program):
            sys.exit(f"{program.name} does not target macOS 14.0")
        if str(Path.home()).encode() in program.read_bytes():
            sys.exit(f"{program.name} names the home folder of whoever builds it")
    return tree, contents / "MacOS/LeanNES", nes


def test_program():
    """A test program for the console (not a game): turns the picture on with one colour and plays a 440 Hz
    tone, then waits for ever. NROM, 16 KiB of program at $C000, 8 KiB of empty tiles."""
    code = bytes.fromhex(
        "78 d8 a2 ff 9a"            # SEI CLD LDX #$FF TXS
        "2c 02 20 10 fb"            # wait for the first vertical blank
        "2c 02 20 10 fb"            # and the second
        "a9 3f 8d 06 20 a9 00 8d 06 20 a9 16 8d 07 20"  # background colour $16 (red) at $3F00
        "a9 00 8d 06 20 8d 06 20"   # address back to $0000
        "a9 01 8d 15 40"            # pulse 1 on
        "a9 bf 8d 00 40"            # duty 50 %, length halted, volume 15
        "a9 fd 8d 02 40 a9 08 8d 03 40"  # period 253: about 440 Hz
        "a9 1e 8d 01 20")           # show the background and the sprites
    wait = 0xC000 + len(code)
    code += bytes([0x4C, wait & 0xFF, wait >> 8, 0x40])  # JMP to itself (wait for ever), then RTI
    rti = wait + 3
    prg = bytearray(code + bytes(0x4000 - len(code)))
    prg[0x3FFA:0x4000] = bytes([rti & 0xFF, rti >> 8, 0x00, 0xC0, rti & 0xFF, rti >> 8])  # NMI, reset, IRQ
    return b"NES\x1a\x01\x01" + bytes(10) + bytes(prg) + bytes(0x2000)


def test(program, nes, number):
    test_dir = BUILD / "test"
    test_dir.mkdir()
    game = test_dir / "test-program.nes"
    game.write_bytes(test_program())
    for binary, text in ((program, f"LeanNES {number}"), (nes, number)):
        said = output(binary, "--version").strip()
        if text not in said:
            sys.exit(f"{binary.name} --version says {said!r}, not {text!r}")
    named = test_dir / "test – ü 日本.nes"  # the app must open a file with any name
    shutil.copy(game, named)
    said = output(program, "--selftest", named, 120, test_dir / "app.ppm")
    print(said, flush=True)
    found = re.search(r"(\d+) sound samples, (\d+) of them not silent", said)
    if not found or int(found.group(1)) < 120 * 700 or int(found.group(2)) < 1000:
        sys.exit("the app made no sound")
    print(output(nes, "run", game, "--frames", "120", "--ppm", test_dir / "nes.ppm", "--wav", test_dir / "nes.wav"),
          flush=True)
    app, cli = (test_dir / "app.ppm").read_bytes(), (test_dir / "nes.ppm").read_bytes()
    if app != cli:
        sys.exit("the app and nes show different pictures after 120 frames")
    pixels = app[len(b"P6\n256 240\n255\n"):]
    if len(set(pixels[i:i + 3] for i in range(0, len(pixels), 3))) != 1 or pixels[:3] == b"\0\0\0":
        sys.exit("the test picture is not one colour")
    print("test: the app and nes show the same picture; the app makes sound", flush=True)
    shutil.rmtree(test_dir)


def entries(tree):
    """Every folder and file below `tree` with its name in the archive, sorted."""
    paths = [tree, *tree.rglob("*")]
    return sorted(((p.relative_to(tree.parent).as_posix(), p) for p in paths), key=lambda entry: entry[0].encode())


def is_program(path):
    if SYSTEM == "windows":
        return path.suffix == ".exe"
    return bool(path.stat().st_mode & stat.S_IXUSR)


def pack_tar(tree, archive, when):
    with archive.open("wb") as raw, gzip.GzipFile("", "wb", 9, raw, mtime=0) as packed, \
            tarfile.open(fileobj=packed, mode="w", format=tarfile.GNU_FORMAT) as file:
        for name, path in entries(tree):
            info = tarfile.TarInfo(name)
            info.mtime = when
            if path.is_dir():
                info.type, info.mode = tarfile.DIRTYPE, 0o755
                file.addfile(info)
            else:
                info.size, info.mode = path.stat().st_size, 0o755 if is_program(path) else 0o644
                with path.open("rb") as content:
                    file.addfile(info, content)


def pack_zip(tree, archive, when):
    moment = time.gmtime(max(when, 315532800))[:6]
    with zipfile.ZipFile(archive, "w") as file:
        for name, path in entries(tree):
            info = zipfile.ZipInfo(name + ("/" if path.is_dir() else ""), moment)
            info.create_system = 3
            if path.is_dir():
                info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10
                file.writestr(info, b"")
            else:
                info.external_attr = (stat.S_IFREG | (0o755 if is_program(path) else 0o644)) << 16
                file.writestr(info, path.read_bytes(), zipfile.ZIP_DEFLATED, 9)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("toolchain", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--compat", type=Path)
    parser.add_argument("--sysroot", type=Path)
    options = parser.parse_args()
    needed = {"linux": set(), "windows": {"sysroot"}, "macos": {"compat"}}[SYSTEM]
    for name in ("compat", "sysroot"):
        if (getattr(options, name) is not None) != (name in needed):
            parser.error(f"--{name} is {'needed' if name in needed else 'not used'} on this system")
    for name in ("toolchain", "out", "compat", "sysroot"):
        if getattr(options, name):
            setattr(options, name, getattr(options, name).resolve())
    prepare_lean_gtk()
    when = int(os.environ["SOURCE_DATE_EPOCH"])
    number = version()
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir()
    check_sources()
    check_proofs(options.toolchain)
    stage = {"linux": stage_linux, "macos": stage_macos, "windows": stage_windows}[SYSTEM]
    tree, program, nes = stage(options, number)
    test(program, nes, number)
    (pack_tar if SYSTEM == "linux" else pack_zip)(tree, options.out, when)
    print("packed", options.out)


if __name__ == "__main__":
    main()
