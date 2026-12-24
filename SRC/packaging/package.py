#!/usr/bin/env python3
"""Check the proofs, build LeanNES and the command-line emulator nes, test them, put the app together and
pack it. One script for all three systems; build-release.sh (Linux), macos/release.sh and
windows/release.ps1 build Tcl/Tk from pinned sources and call it.

    python3 SRC/packaging/package.py --toolchain LEAN --tcltk TCLTK --out FILE [--compat DIR] [--sysroot DIR]

LEAN is the Lean toolchain, TCLTK an install of Tcl/Tk 9.0.4 with its licence texts in TCLTK/licenses.
macOS also needs --compat: libgmp.a and libuv.a for macOS 14, with licence texts in licenses/.
Windows also needs --sysroot: the MSYS2 CLANG64 folder with the C headers and windres.

    python3 SRC/packaging/package.py --gui lean-gtk --toolchain LEAN --out FILE

makes the app with the window of SRC/GUI on lean-gtk, without Tcl/Tk (macOS only so far; not the release). It
needs deps/lean-gtk (SRC/scripts/fetch-lean-gtk.sh) and Apple's Command Line Tools.

The same inputs give the same bytes: sorted names, one time for all files (SOURCE_DATE_EPOCH), no build paths.
No game is built in or shipped. The test at the end runs a small test program that this script writes
(it fills the screen with one colour and plays one tone), through the app and through nes, and compares them.
"""
import argparse
import concurrent.futures
import gzip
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
NATIVE = ROOT / "SRC" / "NATIVE"
GUI = ROOT / "SRC" / "GUI"
LEAN_GTK = ROOT / "deps" / "lean-gtk"
BUILD = ROOT / "build"
SYSTEM = {"darwin": "macos", "win32": "windows"}.get(sys.platform, "linux")
EXE = ".exe" if SYSTEM == "windows" else ""
# Libraries that Windows itself has (Windows 10 1903 or later). Everything else must be in the package.
WINDOWS_LIBRARIES = {name + ".dll" for name in """kernel32 user32 gdi32 advapi32 shell32 ole32 oleaut32 comdlg32
    comctl32 imm32 netapi32 userenv ws2_32 psapi iphlpapi dbghelp crypt32 bcrypt ucrtbase icu uxtheme
    version""".split()} | {"winspool.drv"}

# What is in the lean-gtk app and is not ours or Lean's: lean-gtk, the six fonts it embeds, and what the tables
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
        (NATIVE / "window.c", r'#define VERSION "([^"]+)"'),
        (NATIVE / "window.rc", r'"ProductVersion", "([^"]+)"'),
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
    """Before the long checks: what the lean-gtk app needs, and nes for macOS 14, which macos/release.sh sees to
    for the Tcl/Tk app."""
    if SYSTEM != "macos":
        sys.exit("--gui lean-gtk: only on macOS so far")
    missing = [text for text in ("c/macos/lgtk_appkit.m", *LEAN_GTK_LICENSES.values())
               if not (LEAN_GTK / text).is_file()]
    if missing:
        sys.exit(f"--gui lean-gtk: deps/lean-gtk is missing or not complete (no {missing[0]}); "
                 "run bash SRC/scripts/fetch-lean-gtk.sh")
    os.environ["MACOSX_DEPLOYMENT_TARGET"] = "14.0"
    # Lake does not see that the target has changed: it keeps a nes linked for another macOS.
    nes = LEAN / ".lake/build/bin/nes"
    if nes.exists() and "minos 14.0" not in output("/usr/bin/otool", "-l", nes):
        nes.unlink()


def build_lean_gtk(options, program):
    """The window on lean-gtk, by the script of SRC/GUI that also builds it for developers. The script checks the
    program's signature, which codesign refuses for a program inside an app that is not signed yet."""
    built = BUILD / "leannes-mac"
    run("/bin/bash", GUI / "macos-build.sh", built,
        env=dict(os.environ, PATH=str(options.toolchain / "bin") + os.pathsep + os.environ["PATH"]))
    # lean-gtk compiles one C file that puts the path of lean.h, in the toolchain's folder, into the program. It is
    # written as lean/lean.h, with zeros up to the old length. The app is signed after this.
    path = str(options.toolchain / "include/lean/lean.h").encode()
    built.write_bytes(built.read_bytes().replace(path, b"lean/lean.h".ljust(len(path), b"\0")))
    shutil.move(built, program)


def lean_sources():
    """The C that Lean made from Play.Core and the emulator it imports; not the two programs' main modules."""
    ir = LEAN / ".lake/build/ir"
    names = [ir / "CODE/Nes.c", ir / "CODE/Play/Core.c", *sorted((ir / "CODE/Nes").rglob("*.c"))]
    return sorted(names, key=lambda p: p.relative_to(ir).as_posix())


def compile_program(options, program):
    """The C files that Lean made, the window (window.c) and the sound output (audio.c), into one program."""
    toolchain, tcltk = options.toolchain, options.tcltk
    leanc = toolchain / "bin" / ("leanc" + EXE)
    paths = [f"-ffile-prefix-map={ROOT}=.", f"-ffile-prefix-map={toolchain}=lean"]
    if SYSTEM == "windows":
        root = str(toolchain)
        paths.append(f"-ffile-prefix-map={root[0].lower() + root[1:]}=lean")
    if SYSTEM == "linux":
        os.environ["LEAN_CC"] = shutil.which("gcc") or "cc"
    elif SYSTEM == "macos":
        os.environ["LEAN_CC"] = "/usr/bin/clang"
    sdk = ["-isysroot", output("/usr/bin/xcrun", "--show-sdk-path").strip()] if SYSTEM == "macos" else []

    # Each Lean C file at a fixed place, so that no path of this computer gets into the program.
    ir = LEAN / ".lake/build/ir"
    jobs = []
    for source in lean_sources():
        name = source.relative_to(ir).as_posix().replace("/", "_")[:-2]
        copy = BUILD / "c" / (name + ".c")
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source, copy)
        jobs.append((copy, BUILD / "o" / (name + ".o")))
    (BUILD / "o").mkdir(parents=True, exist_ok=True)

    def compile_one(job):
        source, target = job
        subprocess.run([str(leanc), "-c", "-O3", "-DNDEBUG", *paths, *sdk, "-o", str(target), str(source)],
                       check=True)
    print(f"+ leanc -c -O3 ({len(jobs)} files)", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        list(pool.map(compile_one, jobs))
    objects = [target for _, target in jobs]

    include = ["-I", tcltk / "include"]
    # The two C files of SRC/NATIVE, compiled the same way: window.c, and audio.c (which needs none of the
    # Tcl/Tk and Lean headers).
    native = [(NATIVE / (name + ".c"), BUILD / "o" / (name + ".o")) for name in ("window", "audio")]
    native_objects = [target for _, target in native]
    if SYSTEM == "linux":
        for source, target in native:
            run(leanc, "-c", "-O2", "-DNDEBUG", *paths, *include, "-o", target, source)
        run(leanc, "-o", program, *objects, *native_objects, "-L", toolchain / "lib", "-L", tcltk / "lib",
            "-ltcl9tk9.0", "-ltcl9.0", "-ldl", "-Wl,-rpath,$ORIGIN/../lib", "-s")
    elif SYSTEM == "macos":
        for source, target in native:
            run(leanc, "-c", "-O2", "-DNDEBUG", *paths, *sdk, *include, "-o", target, source)
        run(leanc, *sdk, "-o", program, *objects, *native_objects,
            "-L", options.compat, "-L", toolchain / "lib", "-L", tcltk / "lib", "-ltcl9.0", "-ltcl9tk9.0",
            "-framework", "AudioToolbox", "-framework", "CoreFoundation",
            "-Wl,-rpath,@executable_path/../Frameworks", "-Wl,-S")
    else:
        # leanc has no Windows headers: compile the two files with the same clang and the MinGW-w64 headers.
        headers = sorted((options.sysroot / "lib/clang").glob("*/include"))[-1]
        for source, target in native:
            run(toolchain / "bin/clang.exe", "--target=x86_64-w64-windows-gnu", "-O2", "-DNDEBUG", *paths,
                "-nostdinc", "-isystem", headers, "-isystem", options.sysroot / "include",
                "-I", toolchain / "include", *include, "-c", source, "-o", target)
        run(options.sysroot / "bin/windres.exe", "-i", "window.rc", "-O", "coff", "-o", BUILD / "o/icon.o",
            cwd=NATIVE)
        run(leanc, "-o", program, *objects, *native_objects, BUILD / "o/icon.o", "-L", tcltk / "lib",
            "-ltcl90", "-ltcl9tk90", "-Wl,--subsystem,windows", "-Wl,--stack,16777216",
            "-Wl,--no-insert-timestamp", "-Wl,--build-id=none", "-Wl,-s")


def copy_command_line(folder):
    """nes, the command-line emulator (nes run <game>), next to the app."""
    target = folder / ("nes" + EXE)
    shutil.copy(LEAN / ".lake/build/bin" / ("nes" + EXE), target)
    if SYSTEM == "linux":
        run("strip", target)
    elif SYSTEM == "macos":
        run("/usr/bin/strip", "-S", target)
    return target


def copy_resources(options, folder):
    """The scripts of Tcl/Tk, the window script and the icon."""
    for name in ("tcl9.0", "tk9.0", "tcl9"):
        shutil.copytree(options.tcltk / "lib" / name, folder / name,
                        ignore=shutil.ignore_patterns("demos", "tzdata", "*.sh", "*.a", "*.lib", "pkgIndex.tcl.in"))
    shutil.copy(NATIVE / "window.tcl", folder)
    if SYSTEM != "macos":
        shutil.copy(ROOT / "assets/icon/leannes.png", folder / "icon.png")


def copy_licenses(options, folder):
    folder.mkdir(parents=True)
    shutil.copy(ROOT / "LICENSE", folder / "LeanNES-LICENSE.txt")
    shutil.copy(options.toolchain / "LICENSE", folder / "Lean-LICENSE.txt")
    # Also covers GMP and other libraries that come with Lean, but does not name libuv.
    shutil.copy(options.toolchain / "LICENSES", folder / "Lean-libraries-LICENSES.txt")
    if options.gui == "lean-gtk":
        for name, text in LEAN_GTK_LICENSES.items():
            shutil.copy(LEAN_GTK / text, folder / name)
        # This app has Lean's own libuv in it.
        texts = sorted((ROOT / "SRC/packaging/macos/licenses").glob("*.txt"))
    else:
        texts = sorted((options.tcltk / "licenses").iterdir())
        if SYSTEM == "macos":
            texts += sorted((options.compat / "licenses").iterdir())
    if SYSTEM == "windows":
        texts += sorted(p for p in (options.sysroot / "share/licenses/crt").iterdir() if p.is_file())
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
    for folder in ("bin", "lib", "share/leannes", "share/applications", "share/icons/hicolor/512x512/apps"):
        (tree / folder).mkdir(parents=True)
    compile_program(options, tree / "bin/leannes")
    nes = copy_command_line(tree / "bin")
    for name in ("libtcl9.0.so", "libtcl9tk9.0.so"):
        shutil.copy(options.tcltk / "lib" / name, tree / "lib")
        run("strip", "--strip-unneeded", tree / "lib" / name)
        if "PATH)" in output("readelf", "-d", tree / "lib" / name):  # (RPATH) or (RUNPATH)
            sys.exit(f"{name} has a library search path of its own")
    copy_resources(options, tree / "share/leannes")
    # Named after the package (nes-lean), as the .deb installs them; the command is leannes.
    shutil.copy(ROOT / "SRC/packaging/linux/nes-lean.desktop", tree / "share/applications")
    shutil.copy(ROOT / "assets/icon/leannes.png", tree / "share/icons/hicolor/512x512/apps/nes-lean.png")
    shutil.copy(ROOT / "SRC/packaging/linux/README.txt", tree / "README.txt")
    copy_licenses(options, tree / "share/licenses/leannes")
    return tree, tree / "bin/leannes", nes


def stage_windows(options, number):
    tree = BUILD / "LeanNES"
    (tree / "lib").mkdir(parents=True)
    compile_program(options, tree / "LeanNES.exe")
    nes = copy_command_line(tree)
    for name in ("tcl90.dll", "tcl9tk90.dll"):
        shutil.copy(options.tcltk / "bin" / name, tree)
    copy_resources(options, tree / "lib")
    shutil.copy(ROOT / "SRC/packaging/windows/README.txt", tree / "README.txt")
    copy_licenses(options, tree / "licenses")
    for name in ("LeanNES.exe", "nes.exe", "tcl90.dll", "tcl9tk90.dll"):
        missing = [n for n in imports(tree / name) if n not in WINDOWS_LIBRARIES and not n.startswith("api-ms-win-")
                   and not (tree / n).exists()]
        if missing:
            sys.exit(f"{name} needs libraries that are not in the package: {', '.join(missing)}")
    return tree, tree / "LeanNES.exe", nes


def stage_macos(options, number):
    """LeanNES.app, with either window."""
    lean_gtk = options.gui == "lean-gtk"
    tree = BUILD / "LeanNES.app"
    contents = tree / "Contents"
    for folder in ("MacOS", "Resources"):
        (contents / folder).mkdir(parents=True)
    libraries = []
    if lean_gtk:
        build_lean_gtk(options, contents / "MacOS/LeanNES")
    else:
        compile_program(options, contents / "MacOS/LeanNES")
        (contents / "Frameworks").mkdir()
        for name in ("libtcl9.0.dylib", "libtcl9tk9.0.dylib"):
            libraries.append(Path(shutil.copy(options.tcltk / "lib" / name, contents / "Frameworks")))
        copy_resources(options, contents / "Resources")
    nes = copy_command_line(contents / "MacOS")
    copy_licenses(options, contents / "Resources/Licenses")
    shutil.copy(ROOT / "assets/icon/leannes.icns", contents / "Resources")
    readme = "README-lean-gtk.txt" if lean_gtk else "README.txt"
    shutil.copy(ROOT / "SRC/packaging/macos" / readme, contents / "Resources/README.txt")
    if lean_gtk:
        # The app does not claim .nes files: lean-gtk has no open-file event yet (Q25 in PROGRESS.md), and macOS
        # answers a game dropped on the icon with an error box. LSUIElement: lean-gtk's main ends the program when
        # macOS refuses to make it a normal app, which macOS does for one that is a normal app already. So it is
        # started as an app without a Dock icon, and lean-gtk makes it a normal one at once.
        special = {"LSUIElement": True}
    else:
        special = {"CFBundleDocumentTypes": [{"CFBundleTypeExtensions": ["nes"], "CFBundleTypeName": "NES game file",
                                              "CFBundleTypeRole": "Viewer", "LSHandlerRank": "Alternate"}]}
    with (contents / "Info.plist").open("wb") as file:
        plistlib.dump({
            "CFBundleDevelopmentRegion": "en", "CFBundleDisplayName": "LeanNES", "CFBundleExecutable": "LeanNES",
            "CFBundleIconFile": "leannes.icns", "CFBundleIdentifier": "org.baif.leannes",
            "CFBundleInfoDictionaryVersion": "6.0", "CFBundleName": "LeanNES", "CFBundlePackageType": "APPL",
            "CFBundleShortVersionString": number, "CFBundleVersion": number,
            **special,
            "LSApplicationCategoryType": "public.app-category.games", "LSMinimumSystemVersion": "14.0",
            "NSHighResolutionCapable": True,
            "NSHumanReadableCopyright": "MIT licence. (c) 2026 Beneficial AI Foundation."}, file)
    for path in [*libraries, nes, tree]:
        run("/usr/bin/codesign", "--force", "--sign", "-", path)
    run("/usr/bin/codesign", "--verify", "--deep", "--strict", tree)
    known = r"\s*(/usr/lib/|/System/Library/)" if lean_gtk else r"\s*(@rpath/libtcl9|/usr/lib/|/System/Library/)"
    for program in (contents / "MacOS/LeanNES", nes):
        asked = output("/usr/bin/otool", "-L", program).splitlines()[1:]
        if any(not re.match(known, line) for line in asked):
            sys.exit(f"{program.name} asks for libraries that are not in the app:\n" + "\n".join(asked))
        if "minos 14.0" not in output("/usr/bin/otool", "-l", program):
            sys.exit(f"{program.name} does not target macOS 14.0")
        if lean_gtk and str(Path.home()).encode() in program.read_bytes():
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
    if SYSTEM != "windows":  # a program with a window has no text output there when it is started by hand
        for binary, text in ((program, f"LeanNES {number}"), (nes, number)):
            said = output(binary, "--version").strip()
            if text not in said:
                sys.exit(f"{binary.name} --version says {said!r}, not {text!r}")
    said = output(program, "--selftest", game, 120, test_dir / "app.ppm")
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
    parser.add_argument("--gui", choices=("tcltk", "lean-gtk"), default="tcltk")
    for name in ("toolchain", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--tcltk", type=Path)
    parser.add_argument("--compat", type=Path)
    parser.add_argument("--sysroot", type=Path)
    options = parser.parse_args()
    if options.gui == "tcltk" and not options.tcltk:
        parser.error("the following arguments are required: --tcltk")
    if options.gui == "lean-gtk":
        for name in ("tcltk", "compat", "sysroot"):
            if getattr(options, name):
                parser.error(f"--{name} is not used with --gui lean-gtk")
        prepare_lean_gtk()
    for name in ("toolchain", "tcltk", "out", "compat", "sysroot"):
        if getattr(options, name):
            setattr(options, name, getattr(options, name).resolve())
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
