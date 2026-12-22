import CODE.Nes

open Nes.Cpu

/-! ## `--bench [N]`: instruction-level CPU throughput on the native binary (PLAN.md §4)

A self-contained 6502 program at `$8000` (no ROM), run for `N` instructions:

```
8000  A2 00     LDX #$00
8002  A0 10     LDY #$10
8004  BD 00 02  loop: LDA $0200,X   ; abs,X read (page cross never: X < $100, base $0200)
8007  69 03           ADC #$03
8009  9D 00 03        STA $0300,X   ; abs,X store
800C  2A              ROL A
800D  C9 80           CMP #$80
800F  20 20 80        JSR $8020
8012  E8              INX
8013  D0 EF           BNE loop
8015  88              DEY
8016  D0 EC           BNE loop
8018  4C 00 80        JMP $8000
8020  A5 10     sub:  LDA $10       ; zero-page read
8022  CA              DEX
8023  E8              INX
8024  60              RTS
```
-/

/-- The benchmark program, as `(address, bytes)` chunks. -/
def benchProgram : List (UInt16 × List UInt8) :=
  [(0x8000, [0xA2, 0x00, 0xA0, 0x10,
             0xBD, 0x00, 0x02, 0x69, 0x03, 0x9D, 0x00, 0x03, 0x2A, 0xC9, 0x80,
             0x20, 0x20, 0x80, 0xE8, 0xD0, 0xEF, 0x88, 0xD0, 0xEC, 0x4C, 0x00, 0x80]),
   (0x8020, [0xA5, 0x10, 0xCA, 0xE8, 0x60])]

/-- Flat 64 KiB memory with the benchmark program loaded. A function, called inside `bench`, so
that each run gets a fresh, uniquely referenced memory that `Mem.write` can update in place. A
top-level constant would be shared (persistent), and the first write would have to copy it.
`never_extract` stops the compiler from hoisting the call back into such a constant. -/
@[never_extract, noinline] def mkBenchMem (_ : Unit) : Mem :=
  benchProgram.foldl (init := Vector.replicate 65536 0) fun m (addr, bytes) =>
    (bytes.foldl (init := (m, addr)) fun (m, a) b => (m.write a b, a + 1)).1

/-- Run `n` instructions, threading the memory linearly; returns final state, memory, cycles. -/
def benchRun : Nat → State → Mem → UInt64 → State × Mem × UInt64
  | 0, s, m, cyc => (s, m, cyc)
  | n + 1, s, m, cyc =>
    let (s', m', c) := step s m
    benchRun n s' m' (cyc + c.toUInt64)

def bench (n : Nat) : IO UInt32 := do
  let s0 : State := { State.init with pc := 0x8000 }
  let mem := mkBenchMem ()
  let t0 ← IO.monoNanosNow
  let (s, m, cyc) := benchRun n s0 mem 0
  -- force the result before stopping the clock
  let chk := s.a.toNat + s.x.toNat + s.pc.toNat + (m.read 0x0300).toNat
  if chk == 0xFFFFFFFF then IO.println "unreachable"
  let t1 ← IO.monoNanosNow
  let secs := (t1 - t0).toFloat / 1.0e9
  let ips := n.toFloat / secs
  let cps := cyc.toFloat / secs
  IO.println s!"bench: instruction-level model (Nes.Cpu.step), flat 64 KiB memory, \
    no PPU/APU/mapper; not comparable with `nes run` frames/s"
  IO.println s!"bench: {n} instr, {cyc} cycles in {secs} s"
  IO.println s!"bench: {ips / 1.0e6} M instr/s, {cps / 1.0e6} M cycles/s, \
    {cps / 1789773.0}x NTSC realtime (final pc={s.pc} a={s.a} chk={chk})"
  return 0

/-! ## `run`: headless ROM runner (PLAN.md §3.5, §5.6) -/

open Nes.Frontend

/-- The release this program belongs to, printed by `nes --version`. Change it with each release. -/
def version : String := "1.0.0"

def usage : String :=
"usage:
  nes run <rom.nes> [--frames N] [--png out.png] [--ppm out.ppm] [--hash] [--every K]
                    [--input script] [--wav out.wav]
  nes --bench [N]
  nes --version

run: power on with <rom.nes> (iNES), run N frames (default 60, at least 1; a frame ends when the
  picture chip goes back to the top of the picture, after vblank), then write the final frame as
  PNG/PPM and print its FNV-1a 64 frame hash (the golden-hash definition, over the 256x240
  palette-index bytes) and the frames/s achieved. Use the hash to check that two runs produced
  exactly the same picture.
  Output paths are checked before the run starts. An output that is the ROM or the input
  script (by name, through a symbolic link, or as a hard link) is refused, and so are two
  outputs that are the same file; other files are overwritten. Each option may be given once.
  --every K   write/print every K-th frame instead: out.png -> out-000120.png, ...
  --hash      print the hash of every frame (default: final frame, plus every K-th with --every)
  --input F   controller-1 script: one `frame buttons` pair per line; the buttons hold from
              that frame (0-based) until the next line. buttons = letters from `ABsSUDLR`
              (s = Select, S = Start), `-` = none, or a hex byte (`0x08`, `$08`, or bare
              `08` when not all letters; bit 0..7 = A B Select Start Up Down Left Right).
              `#` starts a comment. UTF-8 (with or without a byte-order mark), or UTF-16 with one.
              Example:  `0 -` / `30 S` / `32 -` / `90 AR`
  --wav F     record the APU output of the whole run (one mixer sample per CPU cycle,
              downsampled to 44.1 kHz) as a 16-bit mono WAV file.
--bench [N]: throughput of the instruction-level CPU model (Nes.Cpu.step) on a fixed loop over a
  flat 64 KiB memory, N instructions (default 50 000 000). No PPU, APU or mapper: it measures a
  different model from `run`, so its NTSC ratio is not the speed of `run`.
--version: print the program's version.

Exit status: 0 done; 1 a file could not be read or written, an output was refused, or the ROM
is not a valid game file; 2 a bad or repeated option, or an input script that is not valid."

/-- Parse a button field: hex (`08`, `0x08`, `$08`) or letters `ABsSUDLR`, `-` for none. -/
def parseButtons (s : String) : Option UInt8 :=
  let hexOf (t : String) : Option UInt8 :=
    if t.isEmpty || t.length > 2 then none else
    t.foldl (fun acc c => acc.bind fun a =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
        else none
      d.map fun d => a * 16 + d.toUInt8) (some 0)
  if s == "-" then some 0
  else if s.startsWith "0x" then hexOf (s.drop 2).toString
  else if s.startsWith "$" then hexOf (s.drop 1).toString
  else if s.all (fun c => "ABsSUDLR".toList.contains c) then
    some <| s.foldl (fun acc c => acc ||| match c with
      | 'A' => 0x01 | 'B' => 0x02 | 's' => 0x04 | 'S' => 0x08
      | 'U' => 0x10 | 'D' => 0x20 | 'L' => 0x40 | _ => 0x80) 0
  else hexOf s

/-- Parse an input script into `(frame, buttons)` events, sorted by frame. -/
def parseScript (txt : String) : Except String (Array (Nat × UInt8)) := do
  let mut out := #[]
  let mut ln := 0
  for line in txt.splitOn "\n" do
    ln := ln + 1
    let body := (line.splitOn "#").headD ""
    let ws := ((body.replace "\t" " ").replace "\r" " ").splitOn " " |>.filter (· ≠ "")
    match ws with
    | [] => pure ()
    | [f, b] =>
      match f.toNat?, parseButtons b with
      | some f, some b => out := out.push (f, b)
      | _, _ => throw s!"input script line {ln}: bad `{body}`"
    | _ => throw s!"input script line {ln}: expected `frame buttons`, got `{body}`"
  return out.qsort (fun a b => a.1 < b.1)

/-- UTF-16 code units (little- or big-endian) to a string; `none` on a broken surrogate pair. -/
def utf16ToString (b : ByteArray) (le : Bool) : Option String := Id.run do
  let unit (i : Nat) : Nat :=
    if le then b[i]!.toNat + 256 * b[i+1]!.toNat else 256 * b[i]!.toNat + b[i+1]!.toNat
  let mut s := ""
  let mut i := 0
  while i + 1 < b.size do
    let u := unit i
    i := i + 2
    if u < 0xD800 || u > 0xDFFF then
      s := s.push (Char.ofNat u)
    else if u < 0xDC00 && i + 1 < b.size then
      let v := unit i
      if v < 0xDC00 || v > 0xDFFF then return none
      i := i + 2
      s := s.push (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)))
    else return none
  return some s

/-- The text of an input script. Accepts UTF-8 with or without a byte-order mark, and UTF-16
with a byte-order mark, which is what Windows PowerShell 5.1 writes with `>` and `Out-File`. -/
def decodeScript (b : ByteArray) : Except String String :=
  let n := b.size
  let bad := "not a text file (expected UTF-8 or UTF-16 text)"
  if n ≥ 3 && b[0]! == 0xEF && b[1]! == 0xBB && b[2]! == 0xBF then
    match String.fromUTF8? (b.extract 3 n) with
    | some s => .ok s
    | none => .error bad
  else if n ≥ 2 && ((b[0]! == 0xFF && b[1]! == 0xFE) || (b[0]! == 0xFE && b[1]! == 0xFF)) then
    if n % 2 != 0 then .error bad else
    match utf16ToString (b.extract 2 n) (b[0]! == 0xFF) with
    | some s => .ok s
    | none => .error bad
  else if b.data.contains 0 then
    -- Text never holds NUL bytes; UTF-16 does, so this is UTF-16 saved without the mark.
    .error "looks like UTF-16 without a byte-order mark (save it as UTF-8, or as UTF-16 with one)"
  else
    match String.fromUTF8? b with
    | some s => .ok s
    | none => .error bad

/-- A file error in plain words, without the operating system's error codes. -/
def ioReason : IO.Error → String
  | .noFileOrDirectory .. => "no such file or folder"
  | .permissionDenied .. => "permission denied"
  | .alreadyExists .. => "already exists"
  | .inappropriateType _ _ details => if details.isEmpty then "not a regular file" else details
  | .resourceExhausted _ _ details => if details.isEmpty then "out of space or resources" else details
  | .resourceBusy _ details => if details.isEmpty then "the file is in use" else details
  | .userError msg => msg
  | e => ((toString e).splitOn "\n").headD (toString e)

/-- The file an IO error is about, when the error names one. -/
def ioFile : IO.Error → Option String
  | .noFileOrDirectory fn .. => some fn
  | .interrupted fn .. => some fn
  | .permissionDenied fn .. => fn
  | .alreadyExists fn .. => fn
  | .inappropriateType fn .. => fn
  | .invalidArgument fn .. => fn
  | .resourceExhausted fn .. => fn
  | .noSuchThing fn .. => fn
  | _ => none

/-- `file: reason` for an IO error, or just the reason when it names no file. -/
def ioMessage (e : IO.Error) : String :=
  match ioFile e with
  | some f => s!"{f}: {ioReason e}"
  | none => ioReason e

structure RunOpts where
  rom : String
  frames : Nat := 60
  png : Option String := none
  ppm : Option String := none
  hash : Bool := false
  every : Option Nat := none
  input : Option String := none
  wav : Option String := none

/-- An error when option `opt` is already among `seen`, the options given so far. -/
def once (seen : List String) (opt : String) : Except String Unit :=
  if seen.contains opt then .error s!"run: {opt} given twice" else .ok ()

/-- Parse the options after `run <rom>`. `seen` holds the options given so far: each may be given
at most once, so a repeated option is an error rather than silently taking the last value. -/
def parseRunOpts : List String → RunOpts → (seen : List String := []) → Except String RunOpts
  | [], o, _ => .ok o
  | "--frames" :: n :: r, o, seen => do
    once seen "--frames"
    match n.toNat? with
    | some k => if k == 0 then .error "--frames: N must be > 0"
                else parseRunOpts r { o with frames := k } ("--frames" :: seen)
    | none => .error s!"--frames: bad count {n}"
  | "--every" :: n :: r, o, seen => do
    once seen "--every"
    match n.toNat? with
    | some k => if k == 0 then .error "--every: K must be > 0"
                else parseRunOpts r { o with every := some k } ("--every" :: seen)
    | none => .error s!"--every: bad count {n}"
  | "--png" :: p :: r, o, seen => do
    once seen "--png"; parseRunOpts r { o with png := some p } ("--png" :: seen)
  | "--ppm" :: p :: r, o, seen => do
    once seen "--ppm"; parseRunOpts r { o with ppm := some p } ("--ppm" :: seen)
  | "--input" :: p :: r, o, seen => do
    once seen "--input"; parseRunOpts r { o with input := some p } ("--input" :: seen)
  | "--wav" :: p :: r, o, seen => do
    once seen "--wav"; parseRunOpts r { o with wav := some p } ("--wav" :: seen)
  | "--hash" :: r, o, seen => do
    once seen "--hash"; parseRunOpts r { o with hash := true } ("--hash" :: seen)
  | a :: _, _, _ => .error s!"run: unexpected argument `{a}`"

/-- `out.png` → `out-000120.png`. -/
def numbered (path : String) (k : Nat) : String :=
  let p : System.FilePath := path
  let num := toString k
  let pad := "".pushn '0' (6 - num.length) ++ num
  match p.extension with
  | some e => (p.withExtension "").toString ++ s!"-{pad}." ++ e
  | none => path ++ s!"-{pad}"

/-- Two resolved paths name the same file. Windows and macOS file systems usually ignore letter
case, so there the comparison does too. Limits: `String.toLower` folds only ASCII letters, and on a
case-sensitive macOS volume two names that differ only in case are taken as one file (which can
only refuse a write, never allow one). -/
def samePath (a b : System.FilePath) : Bool :=
  if System.Platform.isWindows || System.Platform.isOSX then
    a.toString.toLower == b.toString.toLower
  else a == b

/-- The resolved path of `p`, or `none` when it cannot be resolved. A pipe (`/dev/stdin` fed by
`|`, or bash's `<(...)` and `>(...)`) has no path to resolve to. -/
def resolve? (p : System.FilePath) : IO (Option System.FilePath) := do
  match ← (IO.FS.realPath p).toBaseIO with
  | .ok r => return some r
  | .error _ => return none

/-- A regular file the run reads: what it is, its resolved path, and its metadata. -/
abbrev ReadFile := String × System.FilePath × IO.FS.Metadata

/-- Hard links to one file share its size, modification time and link count. Two different
files that both have more than one link practically never agree on all three. -/
def sameLinkedFile (a b : IO.FS.Metadata) : Bool :=
  a.numLinks > 1 && a.numLinks == b.numLinks && a.byteSize == b.byteSize && a.modified == b.modified

/-- The regular files among `files` (what each is, and its path), for `refuseOutput`. Files that
are not regular files (pipes, devices) are left out: no output can replace them. -/
def readFiles (files : List (String × System.FilePath)) : IO (List ReadFile) := do
  let mut out := []
  for (what, p) in files do
    if let .ok md ← p.metadata.toBaseIO then
      if md.type matches .file then
        if let some r ← resolve? p then out := out ++ [(what, r, md)]
  return out

/-- Why output `p` (of option `opt`) must not be written: it is a folder, or it is one of the
files the run reads. Never throws: a path that cannot be examined is left to the write. -/
def refuseOutput (reads : List ReadFile) (opt p : String) : IO (Option String) := do
  let path : System.FilePath := p
  let .ok md ← path.metadata.toBaseIO | return none
  match md.type with
  | .dir => return some s!"{opt} {p}: is a folder"
  | .file =>
    let rp? ← resolve? path
    for (what, q, m) in reads do
      if rp?.any (samePath · q) || sameLinkedFile md m then
        return some s!"{opt} {p}: is {what}; refusing to overwrite it"
    return none
  | _ => return none

/-- Check before the run that `p` can be written. An existing file is opened for appending,
which changes nothing in it. A new file is created and removed again at once (through a dangling
symbolic link, the link's target), so a run that fails or is stopped later leaves no empty file.
A pipe or device is not opened: opening and closing a pipe would end it for its reader. -/
def probeWrite (p : System.FilePath) : IO Unit := do
  match ← p.metadata.toBaseIO with
  | .ok md => if md.type matches .file then discard <| IO.FS.Handle.mk p .append
  | .error (.noFileOrDirectory ..) =>
    discard <| IO.FS.Handle.mk p .append
    let made := (← resolve? p).getD p
    try IO.FS.removeFile made catch _ => pure ()
  | .error _ => discard <| IO.FS.Handle.mk p .append

/-- Where output `p` lands, for comparing outputs with each other: an existing file through any
symbolic link (`IO.FS.realPath`); a new file as its resolved folder joined with its name; failing
that, the path made absolute. Spellings such as `x.png`, `./x.png` and `/full/path/x.png` agree. -/
def outTarget (p : System.FilePath) : IO System.FilePath := do
  if let some r ← resolve? p then return r
  let dir := p.parent.getD "."
  if let (some d, some name) := (← resolve? dir, p.fileName) then return d / name
  if p.isAbsolute then return p else return (← IO.currentDir) / p

/-- Where the numbered files of output `p` land (`--every`): its folder, resolved, joined with its
name. The numbered files are new names in that folder, so `p` itself is not followed as a link. -/
def outBase (p : System.FilePath) : IO System.FilePath := do
  let dir := p.parent.getD "."
  if let (some d, some name) := (← resolve? dir, p.fileName) then return d / name
  if p.isAbsolute then return p else return (← IO.currentDir) / p

/-- The frame number `k` with `numbered base k = q`, if `q` has that form: the digits after the
last `-` of its name without the extension. Only a candidate; the caller checks it. -/
def numberOf? (q : System.FilePath) : Option Nat :=
  ((q.withExtension "").fileName.getD "" |>.splitOn "-").getLast?.bind String.toNat?

/-- An output option as the run will write it: one file, or (with `--every K`) the numbered files
of a base path for frames `K, 2K, …` up to `frames`. -/
inductive OutFiles where
  | one (target : System.FilePath) (md : Option IO.FS.Metadata)
  | numbered (base : System.FilePath) (every frames : Nat)

/-- Why two outputs collide, or `none`. Two single files collide when they resolve to one path,
or are hard links to one file. Two numbered families collide when their bases agree. A single file
collides with a numbered family when it is one of the family's files. -/
def collide : OutFiles → OutFiles → Option String
  | .one a ma, .one b mb =>
    if samePath a b then some "" else
    match ma, mb with
    | some ma, some mb => if sameLinkedFile ma mb then some "" else none
    | _, _ => none
  | .numbered a e f, .numbered b _ _ => if e ≤ f && samePath a b then some "" else none
  | .numbered base e f, .one q _ | .one q _, .numbered base e f =>
    match numberOf? q with
    | some k =>
      if 0 < k && k ≤ f && k % e == 0 && samePath (numbered base.toString k) q then
        some s!" for frame {k}"
      else none
    | none => none

/-- Refuse two output options that would write the same file: one would silently replace the
other. Returns the error line for the first clash, naming both options. -/
def outputClash (o : RunOpts) : IO (Option String) := do
  let mut outs : List (String × String × OutFiles) := []
  for (opt, p?, family) in [("--png", o.png, true), ("--ppm", o.ppm, true), ("--wav", o.wav, false)] do
    if let some p := p? then
      let f ← match family, o.every with
        | true, some e => pure (OutFiles.numbered (← outBase p) e o.frames)
        | _, _ => do
          let md := match ← (p : System.FilePath).metadata.toBaseIO with
            | .ok md => if md.type matches .file then some md else none
            | .error _ => none
          pure (OutFiles.one (← outTarget p) md)
      for (opt', p', f') in outs do
        if let some detail := collide f' f then
          return some s!"{opt} {p}: is also the {opt'} {p'} output{detail}; \
            give each output its own file"
      outs := outs ++ [(opt, p, f)]
  return none

/-- Write an output file, unless it would replace a file the run reads. A failed write (a full
disk, say) names the file. -/
def writeOut (reads : List ReadFile) (opt p : String) (data : ByteArray) :
    IO Unit := do
  if let some msg ← refuseOutput reads opt p then throw (IO.userError msg)
  try IO.FS.writeBinFile p data
  catch e => throw (IO.userError s!"{opt} {p}: {ioReason e}")

def writeFrame (reads : List ReadFile) (o : RunOpts) (n : Nes.System.Nes)
    (k : Option Nat) : IO Unit := do
  if o.png.isNone && o.ppm.isNone then return
  let rgb := toRgb n.ppu.frame n.ppu.emphasis
  let name (p : String) := match k with | some k => numbered p k | none => p
  if let some p := o.png then writeOut reads "--png" (name p) (png rgb 256 240)
  if let some p := o.ppm then writeOut reads "--ppm" (name p) (ppm rgb 256 240)

def runRom (o : RunOpts) : IO UInt32 := do
  let romPath : System.FilePath := o.rom
  if ← romPath.isDir then
    IO.eprintln s!"run: {o.rom}: is a folder, not a game file"; return 1
  let bytes ← match ← (IO.FS.readBinFile o.rom).toBaseIO with
    | .ok b => pure b
    | .error e => IO.eprintln s!"run: {o.rom}: {ioReason e}"; return 1
  let cart ← match Nes.Cart.Cart.load bytes with
    | .ok c => pure c
    | .error e => IO.eprintln s!"run: {o.rom}: {e}"; return 1
  let script ← match o.input with
    | none => pure #[]
    | some p =>
      if ← (p : System.FilePath).isDir then
        IO.eprintln s!"run: --input {p}: is a folder, not a script"; return 1
      let raw ← match ← (IO.FS.readBinFile p).toBaseIO with
        | .ok b => pure b
        | .error e => IO.eprintln s!"run: --input {p}: {ioReason e}"; return 1
      match decodeScript raw >>= parseScript with
      | .ok s => pure s
      | .error e => IO.eprintln s!"run: --input {p}: {e}"; return 2
  -- The files this run reads; no output may replace them.
  let reads ← if o.png.isNone && o.ppm.isNone && o.wav.isNone then pure [] else
    readFiles ([("the ROM being run", (o.rom : System.FilePath))] ++
      (o.input.map fun p => [("the input script", (p : System.FilePath))]).getD [])
  -- Check every output before emulating, so a bad path does not cost the whole run. The checks
  -- leave no new file behind, so there is nothing to clean up when one fails.
  let firstName (p : String) : Option String := match o.every with
    | some e => if e ≤ o.frames then some (numbered p e) else none
    | none => some p
  if let some msg ← outputClash o then
    IO.eprintln s!"run: {msg}"; return 1
  let outs := [("--png", o.png.bind firstName), ("--ppm", o.ppm.bind firstName), ("--wav", o.wav)]
  for (opt, p?) in outs do
    if let some p := p? then
      if let some msg ← refuseOutput reads opt p then
        IO.eprintln s!"run: {msg}"; return 1
      if let .error e ← (probeWrite p).toBaseIO then
        IO.eprintln s!"run: {opt} {p}: {ioReason e}"; return 1
  let mut n := Nes.System.Nes.powerOn cart
  let mut si := 0
  let mut buttons : UInt8 := 0
  let mut busy : Nat := 0  -- nanoseconds spent emulating (excludes encoding/IO)
  let mut ds := Downsampler.init
  for f in [0:o.frames] do
    while h : si < script.size do
      if script[si].1 ≤ f then buttons := script[si].2; si := si + 1 else break
    let t0 ← IO.monoNanosNow
    n := { n with pads := n.pads.setButtons buttons 0 }
    if o.wav.isSome then
      let (n', ds') := n.runFrameAudio ds
      n := n'; ds := ds'
    else
      n := n.runFrame
    -- force the frame before stopping the clock
    let chk := n.ppu.frame.size + n.clock.cpuCycles.toNat
    if chk == 0 then IO.println "unreachable"
    busy := busy + ((← IO.monoNanosNow) - t0)
    let k := f + 1
    let isLast := k == o.frames
    let sel := match o.every with | some e => k % e == 0 | none => isLast
    if sel && o.every.isSome then writeFrame reads o n (some k)
    if isLast && o.every.isNone then writeFrame reads o n none
    if (o.hash && o.every.isNone) || sel || isLast then
      IO.println s!"frame {k}: {hex64 (frameHash n.ppu.frame)}"
  if let some p := o.wav then
    writeOut reads "--wav" p (wav ds.out audioHz.toUInt32)
    IO.println s!"wav: {p}: {ds.out.size / 2} samples at {audioHz} Hz"
  let secs := busy.toFloat / 1.0e9
  let speed := if busy == 0 then "" else
    s!" = {o.frames.toFloat / secs} frames/s ({o.frames.toFloat / secs / 60.0988}x NTSC realtime)"
  IO.println s!"run: {o.frames} frames, {n.clock.cpuCycles} CPU cycles in {secs} s{speed}"
  return 0

/-- Headless CLI entry point (PLAN.md §5.6). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--bench"] => bench 50_000_000
  | ["--bench", n] =>
    match n.toNat? with
    | some k => bench k
    | none => IO.eprintln s!"--bench: bad count {n}"; return 2
  | "run" :: rom :: rest =>
    match parseRunOpts rest { rom } with
    | .ok o =>
      -- File errors that the checks above did not catch (a full disk, a file removed during
      -- the run): one plain line and exit 1, not an uncaught exception.
      match ← (runRom o).toBaseIO with
      | .ok code => return code
      | .error e => IO.eprintln s!"run: {ioMessage e}"; return 1
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
  | ["--help"] | ["-h"] | ["help"] => IO.println usage; return 0
  | ["--version"] | ["version"] => IO.println s!"nes-lean {version}"; return 0
  | _ => IO.eprintln usage; return 2
