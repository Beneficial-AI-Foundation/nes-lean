import GUITest.App

/-!
# The frame test: the app plays a game exactly as `Play.frame` does (GUI_PLAN.md D-e)

600 frames of a game go through the whole app (`GUI.App.program` on lean-gtk's runtime, with its host
configuration) and, beside it, through `Play.frame` called directly. After every message these are
compared:

* **the picture on the screen**: every pixel of the rendered surface that the runtime presents, at
  size 1, with `rgb` of the session run directly. For a message that ran two frames it is the second
  one's, as only that is presented;
* **the picture store** in the model, from which the surface is drawn;
* **the sound**: the bytes of the `pcm` effects of the message with `Play.pcm` of each frame it ran.

At the end the whole sessions are compared too.

The keys of the script reach the app as key events, and `Play.frame` as button bits, which `buttons`
works out from the script itself and not with `GUI.Pad`. Some messages run no frame, many one,
most two. There are a pause and a reset in the middle.

The window here is that of macOS, without a menu bar in it (`Pad.Backend.mac`; no Mac is needed).
The path of a frame is the same, but the picture then starts at the window's corner, where
lean-gtk copies its pixels; anywhere else it computes each one, which takes about 70 ms a picture.
With the menu bar the surface is compared in `app.endToEnd` and `app.ownership`.
-/

namespace GUITest.Frames

open LeanGtk GUI GUI.App GUITest.App

/-! ## The two games -/

/-- The root folder of the repository, whether the tests run there or in `SRC/GUI`, or somewhere else
with the program still in its build folder. -/
def repository : IO System.FilePath := do
  let mut places : List System.FilePath := ["../..", "."]
  let mut above := (← IO.appPath).parent
  for _ in [0:8] do
    if let some folder := above then
      places := places ++ [folder]
      above := folder.parent
  for place in places do
    if ← (place / "SRC" / "scripts" / "fetch-testdata.sh").pathExists then return place
  throw (IO.userError "the repository is not found; run gui-tests in SRC/GUI")

/-- nes15 by Mathew Brenaman, from the test data. Without the file the test fails. -/
def nes15 : IO ByteArray := do
  let path := (← repository) / "SRC" / "LEAN" / "testdata" / "nes-test-roms" / "nes15-1.0.0" / "nes15-NTSC.nes"
  unless ← path.pathExists do
    throw (IO.userError s!"{path} is missing: run `bash SRC/scripts/fetch-testdata.sh` at the \
      repository root")
  IO.FS.readBinFile path

/-- A program that turns the picture on with one colour, plays a tone of 440 Hz, and waits for ever. In each
vertical blank it runs `blank`, if that is not empty. -/
def toneAnd (blank : ByteArray) : ByteArray :=
  let start := ByteArray.mk #[
    0x78, 0xD8, 0xA2, 0xFF, 0x9A,             -- SEI; CLD; LDX #$FF; TXS
    0x2C, 0x02, 0x20, 0x10, 0xFB,             -- wait for the first vertical blank
    0x2C, 0x02, 0x20, 0x10, 0xFB,             -- and the second
    0xA9, 0x3F, 0x8D, 0x06, 0x20, 0xA9, 0x00, 0x8D, 0x06, 0x20, 0xA9, 0x16, 0x8D, 0x07, 0x20, -- red
    0xA9, 0x00, 0x8D, 0x06, 0x20, 0x8D, 0x06, 0x20, -- address back to $0000
    0xA9, 0x01, 0x8D, 0x15, 0x40,             -- square wave 1 on
    0xA9, 0xBF, 0x8D, 0x00, 0x40,             -- full, constant volume
    0xA9, 0xFD, 0x8D, 0x02, 0x40, 0xA9, 0x08, 0x8D, 0x03, 0x40, -- about 440 Hz
    0xA9, 0x1E, 0x8D, 0x01, 0x20]             -- the picture on
  let interrupt := if blank.isEmpty then .empty else ByteArray.mk #[0xA9, 0x80, 0x8D, 0x00, 0x20] -- NMI on
  let start := start ++ interrupt
  let low := fun (n : Nat) => n.toUInt8
  let wait := 0xC000 + start.size
  let code := start ++ ByteArray.mk #[0x4C, low wait, low (wait / 256)] ++ blank ++ ByteArray.mk #[0x40] -- JMP to itself; RTI
  let nmi := wait + 3
  let vectors := ByteArray.mk
    #[low nmi, low (nmi / 256), 0x00, 0xC0, low nmi, low (nmi / 256)]
  let zeros := fun (n : Nat) => ByteArray.mk (Array.replicate n 0)
  ByteArray.mk #[0x4E, 0x45, 0x53, 0x1A, 1, 1] ++ zeros 10 ++
    code ++ zeros (0x4000 - 6 - code.size) ++ vectors ++ zeros 0x2000

/-- The release test program: the same bytes as `test_program()` of `SRC/packaging/package.py`. Not a game. -/
def testProgram : ByteArray := toneAnd .empty

/-- One whose colour changes in every frame, red and green in turn. On macOS lean-gtk does not show a picture
that is equal to the last one, so a test that counts pictures needs this. -/
def movingProgram : ByteArray := toneAnd <| ByteArray.mk #[
  0xA9, 0x3F, 0x8D, 0x06, 0x20, 0xA9, 0x00, 0x8D, 0x06, 0x20, -- the address of the colour
  0xA5, 0x00, 0x49, 0x3C, 0x85, 0x00, 0x49, 0x16, 0x8D, 0x07, 0x20, -- $00 ^= $3C; $00 ^ $16 is red or green
  0xA9, 0x00, 0x8D, 0x06, 0x20, 0x8D, 0x06, 0x20] -- address back to $0000

/-! ## The script -/

/-- How many frames are played. -/
def frames : Nat := 600

/-- How many frames of the game are due at message `k`, before the end. -/
def gap (k : Nat) : Nat := #[2, 1, 2, 2, 1, 0, 2, 1, 2, 1, 2, 2][k % 12]!

/-- Before this message the game is paused, some time passes, and it goes on. -/
def pauseAt : Nat := 160

/-- Before this message the key R is pressed. -/
def resetAt : Nat := 250

/-- A key of the pad held for a while: pressed before message `down` and let go before message `up`.
If the two are equal it is a tap between two messages. -/
structure Hold where
  /-- What the key types. -/
  key : LogicalKey
  /-- Its code on macOS. -/
  code : UInt32
  /-- Its bit in the second argument of `Play.frame`. -/
  bit : UInt32
  down : Nat
  up : Nat

/-- The keys and buttons, in the order in which the script goes through them. -/
def buttonKeys : Array (LogicalKey × UInt32 × UInt32) := #[
  (.enter, 36, 0x08), (.right, 124, 0x80), (.down, 125, 0x20), (.left, 123, 0x40), (.up, 126, 0x10),
  (.character 'x', 7, 0x01), (.tab, 48, 0x04), (.character 'z', 6, 0x02)]

/-- A key every eighth message, each held for 0 to 4 messages, every fifth together with the next
one but one; Left and Right at once near the end. None is held around the pause. -/
def holds : List Hold := Id.run do
  let hold := fun (n down length : Nat) =>
    let (key, code, bit) := buttonKeys[n % 8]!
    let down := if gap down == 0 then down + 1 else down
    ({ key, code, bit, down, up := down + length } : Hold)
  let mut out := []
  for j in [0:45] do
    let down := 8 * j + 3
    if down + 14 < pauseAt || pauseAt + 4 < down then
      out := hold j down (j % 5) :: out
      if j % 5 == 4 then out := hold (j + 2) (down + 1) 3 :: out
  return hold 1 370 6 :: hold 3 372 9 :: out.reverse

/-- What `Play.frame` must be given for each frame of message `k`. `time i` is the number of frames
that were due up to message `i`. A key let go counts for 30 ms more, that is for the frames at most
one frame later; Left and Right at once, or Up and Down, are none. -/
def buttons (time : Array Nat) (k : Nat) : UInt32 :=
  let bits := holds.foldl (init := (0 : UInt32)) fun bits h =>
    if h.down ≤ k && (k < h.up || time[k]! - time[h.up]! ≤ 1) then bits ||| h.bit else bits
  let without := fun (pair bits : UInt32) => if bits &&& pair == pair then bits - pair else bits
  without 0x30 (without 0xC0 bits)

/-! ## The comparison -/

/-- What a run has shown. -/
structure Result where
  /-- Messages that ran no frame, one and two. -/
  runs : Array Nat := #[0, 0, 0]
  /-- The different pictures. -/
  pictures : Std.HashSet UInt64 := {}
  /-- The different button states. -/
  states : Std.HashSet UInt32 := {}
  /-- Bytes of sound, and those that are not 0. -/
  sound : Nat := 0
  loud : Nat := 0
  /-- The last session run directly. -/
  last : Play.Session

/-- `Play.frame` called directly for these button states: the session, and the sound of all. -/
def runDirect (session : Play.Session) (states : List UInt32) : Play.Session × ByteArray :=
  states.foldl (init := (session, .empty)) fun (session, sound) keys =>
    let session := Play.frame session keys
    (session, sound ++ Play.pcm session)

/-- Play `rom` both ways, at the same time, and compare. -/
def compare (rom : ByteArray) : IO Result := do
  let s : Settings := { settings with backend := .mac, game := some "/x/game.nes" }
  let files := fun (_ : String) => Except.ok rom
  let p := program s
  let (state, count) ← begin s files
  let mut state := state
  let mut count := count
  let mut hand ← get "game" (Play.load rom)
  let mut result : Result := { last := hand }
  let mut time := #[]
  let mut done := 0
  -- The first reading of the clock only sets the starting point.
  let mut now := Pace.period
  (state, count) := drive p files state (.clock now) count
  let tap := fun (c : Char) => [true, false].map fun down =>
    HostInput.native (.key { physical := 200, logical := .character c, down })
  for k in [0:2 * frames] do
    if done == frames then break
    let due := min (gap k) (frames - done)
    done := done + due
    time := time.push done
    if k == pauseAt then
      for event in tap 'p' do (state, count) := drive p files state event count
      check "the app is paused" state.model.shell.paused
      for _ in [0:3] do
        now := now + Pace.period
        (state, count) := drive p files state (.clock now) count
      for event in tap 'p' do (state, count) := drive p files state event count
      -- The end of the pause sets a new starting point.
      now := now + Pace.period
      (state, count) := drive p files state (.clock now) count
      check "nothing ran in the pause" count.sound.isEmpty
    if k == resetAt then
      for event in tap 'r' do (state, count) := drive p files state event count
    let states := (List.range due).map fun i =>
      buttons time k ||| (if k == resetAt && i == 0 then 0x200 else 0)
    let session := hand
    let direct := Task.spawn fun _ => runDirect session states
    for (at_, down) in [(Hold.down, true), (Hold.up, false)] do
      for h in holds do
        if at_ h == k then
          let event : KeyEvent := { physical := h.code, logical := h.key, down }
          (state, count) := drive p files state (.native (.key event)) count
    if due == 0 then
      -- lean-gtk's host sends no message before a frame is due, so this one is made by hand.
      let info : FrameInfo := ⟨state.host.clock.animation, 0⟩
      (state, count) := drive p files state (.retry [{ message := .shell (.frame info) }]) count
    else
      now := now + due * Pace.period
      (state, count) := drive p files state (.clock now) count
    let (after, sound) := direct.get
    hand := after
    result := { result with states := result.states.insertMany states }
    let here := s!"message {k}, frame {done}"
    if let some e := count.errors.head? then throw (IO.userError s!"{here}: runtime error: {e}")
    check s!"{here}: {sound.size} bytes of sound as from Play.frame, found {count.sound.size}"
      (count.sound == sound)
    count := {}
    let picture := opaqueRgba hand.rgb
    let some game := state.model.shell.game | throw (IO.userError s!"{here}: no game")
    check s!"{here}: the picture store is Play.frame's picture"
      (game.picture.map (·.image.bytes) == some picture)
    let some front := state.front | throw (IO.userError s!"{here}: nothing is presented")
    check s!"{here}: the screen shows Play.frame's picture" (front.surface.bytes == picture)
    result := { result with
      runs := result.runs.modify due (· + 1)
      pictures := result.pictures.insert (Nes.Frontend.fnv1a64 hand.rgb)
      sound := result.sound + sound.size
      loud := sound.foldl (fun n b => if b == 0 then n else n + 1) result.loud }
  check s!"{frames} frames were played, found {done}" (done == frames)
  let some game := state.model.shell.game | throw (IO.userError "no game at the end")
  check "the sessions are the same at the end" (seen game.session == seen hand)
  check s!"no frame was dropped, found {game.clock.dropped}" (game.clock.dropped == 0)
  check s!"messages with 0, 1 and 2 frames, found {result.runs}"
    (result.runs.all (· ≥ 30) && result.runs[2]! ≥ 100)
  check s!"about 734 samples a frame, found {result.sound} bytes" (result.sound > frames * 1460)
  check s!"every button, and no button, was tried, found {result.states.size} states"
    (result.states.contains 0 && buttonKeys.all fun (_, _, bit) => result.states.contains bit)
  return { result with last := hand }

/-- 600 frames of nes15 through the app give the pictures and the sound of `Play.frame`. The keys
do something in the game: the picture changes many times, and there is sound. -/
def nes15Frames : Case where
  name := "frames.nes15"
  run := do
    let r ← compare (← nes15)
    check s!"many pictures, found {r.pictures.size}" (r.pictures.size ≥ 20)
    check s!"sound that can be heard, found {r.loud} bytes" (r.loud > 10000)

/-- The same for the release test program: a picture of one colour, and a tone. -/
def testProgramFrames : Case where
  name := "frames.testProgram"
  run := do
    let r ← compare testProgram
    let rgb := r.last.rgb
    check "a picture of one colour, not black" ((List.range (rgb.size / 3)).all fun i =>
      rgb[3 * i]! == rgb[0]! && rgb[3 * i + 1]! == rgb[1]! && rgb[3 * i + 2]! == rgb[2]!)
    check "that is not black" (rgb[0]! != 0)
    check s!"a tone, found {r.loud} bytes" (r.loud > 100000)

end GUITest.Frames
