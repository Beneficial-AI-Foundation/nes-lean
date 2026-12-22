import GUI.Hello
import GUI.Sound
import GUITest.Frames
import GUITest.Kit
import LeanGtk.Test.Audio

/-!
# Tests of `GUI.Sound`, and of the tone of `leannes-hello --tone`

No test opens a sound device or connects to a sound server: a developer's computer has one, and a test
stays silent. lean-gtk's `Test.Audio.run` plays requests on a device that records what it is given, by a
made-up clock, so `audio.game` compares the very bytes that a device receives. `audio.output` gives
`withOutput` a made-up session. The real path to a sound server is checked by `scripts/pulse-tone.sh`,
against a private one.
-/

namespace GUITest.Sound

open LeanGtk GUI

/-- What a recording device hears of these requests, each with its time in nanoseconds. -/
private def record (requests : List (Nat × Audio.Request)) : IO (ByteArray × Audio.Status) := do
  let outcome ← get "the run" (Test.Audio.run ((0, GUI.Sound.start) :: requests))
  let heard ← get "the recording" (outcome.pcm GUI.Sound.player.id)
  return (heard.bytes, outcome.status GUI.Sound.player.id)

/-- The stream has the format of the emulator's sound, and lean-gtk accepts it; samples are written as
they are, and dropping the queued sound is a flush of the same stream. -/
def requests : Case where
  name := "audio.requests"
  run := do
    check "44100 samples a second, one channel, 16 bits, low byte first" (GUI.Sound.player.spec ==
      { rate := 44100, channels := .mono, format := .s16le })
    let samples := ByteArray.mk #[1, 2, 3, 4]
    check "samples are written unchanged"
      (GUI.Sound.request (.pcm samples) == .write GUI.Sound.player.id samples)
    check "dropping the sound is a flush" (GUI.Sound.request .soundClear == .flush GUI.Sound.player.id)
    let (heard, status) ← record [(0, GUI.Sound.request (.pcm samples))]
    check "a write of two samples is heard" (heard.extract 0 4 == samples && status.accepted == 2)

/-- Ten seconds of a game, frame by frame at the console's pace: the device gets exactly the bytes that
`Play.frame` makes, none is dropped and there is no gap. The first five frames are there at the start:
a real device waits until it has 80 ms of sound, and the recording one begins at once. -/
def game : Case where
  name := "audio.game"
  run := do
    let mut session ← get "the program" (Play.load Frames.testProgram)
    let mut sound := ByteArray.empty
    let mut asked := #[]
    for k in [0:600] do
      session := Play.frame session 0
      let samples := Play.pcm session
      sound := sound ++ samples
      asked := asked.push ((k - 4) * Pace.period, GUI.Sound.request (.pcm samples))
    check s!"the program makes sound for ten seconds, found {sound.size} bytes"
      (sound.size > 870000 && sound.toList.any (· != 0))
    let (heard, status) ← record asked.toList
    check s!"the device gets the {sound.size} bytes of Play.frame, found {heard.size}"
      (heard.extract 0 sound.size == sound)
    check "and after them only silence" ((heard.extract sound.size heard.size).toList.all (· == 0))
    -- The one gap counted is the end of the sound.
    check s!"nothing is dropped and there is no gap, found {repr status}"
      (status.accepted == sound.size / 2 && status.dropped == 0 && status.underruns ≤ 1)

/-- Sound dropped by the app (a pause, a new game, sound turned off) is not heard later, and the sound
after it is. Sound that comes too fast is dropped too, so that it does not stay behind the picture. -/
def dropped : Case where
  name := "audio.dropped"
  run := do
    let piece := fun (value : UInt8) (samples : Nat) =>
      GUI.Sound.request (.pcm ⟨Array.replicate (2 * samples) value⟩)
    -- 200 ms of 1; dropped at once; 200 ms of 2.
    let (heard, status) ← record [(0, piece 1 8820), (0, GUI.Sound.request .soundClear), (0, piece 2 8820)]
    check s!"dropped sound is not heard, found {repr status}"
      (!heard.toList.contains 1 && status.dropped == 8820)
    check "the sound after it is heard whole" (heard.toList.countP (· == 2) == 17640)
    -- Three pieces of 200 ms at once: at most 250 ms wait.
    let (heard, status) ← record [(0, piece 1 8820), (0, piece 2 8820), (0, piece 3 8820)]
    check s!"a backlog is dropped, found {repr status}"
      (status.dropped > 0 && status.accepted == 3 * 8820)
    check "and the latest sound is heard whole" (heard.toList.countP (· == 3) == 17640)

/-- `withOutput` with a made-up session: whether there is a device, what is sent and in which order, and
what happens to errors. -/
def output : Case where
  name := "audio.output"
  run := do
    let asked : IO.Ref (Array Audio.Request) ← IO.mkRef #[]
    let said : IO.Ref (Array String) ← IO.mkRef #[]
    let log := fun why => said.modify (·.push why)
    -- A session whose stream is in the state `state` when it is asked for the `n`th time.
    let session := fun (state : Nat → Audio.StreamState) (_ : Driver.Audio.Config)
        (use : Driver.Audio.Session → IO Bool) => do
      asked.set #[]
      let count ← IO.mkRef 0
      use { handle := fun
        | .query _ => return some { state := state (← count.modifyGet fun n => (n, n + 1)) }
        | r => do asked.modify (·.push r); return none }
    let samples := ByteArray.mk #[1, 0]
    let use := fun (o : GUI.Sound.Output) => do o.play (.pcm samples); o.play .soundClear; return o.ready
    let id := GUI.Sound.player.id
    let slow := fun n => if n < 3 then Audio.StreamState.starting else .playing
    check "a device that starts after a moment is ready" (← GUI.Sound.withOutput (session slow) use (log := log))
    check "the stream is opened, used and ended at once"
      ((← asked.get) == #[GUI.Sound.start, .write id samples, .flush id, .stop id false])
    check "with drain it is played to its end" (← GUI.Sound.withOutput (session slow) use (drain := true) (log := log))
    check "by the last request" ((← asked.get).back? == some (.stop id true))
    check "a device that does not answer counts as ready"
      (← GUI.Sound.withOutput (session fun _ => .starting) use (log := log))
    check "a device that fails is not ready"
      (!(← GUI.Sound.withOutput (session fun _ => .failed "no server") use (log := log)))
    check "nothing was said so far" (← said.get).isEmpty
    let refused := fun (_ : Driver.Audio.Config) (_ : Driver.Audio.Session → IO Bool) =>
      (throw (IO.userError "no session") : IO Bool)
    check "without a session the program runs in silence" (!(← GUI.Sound.withOutput refused use (log := log)))
    check "and the reason is said" ((← said.get) == #["no session"])
    let error ← try
        discard <| GUI.Sound.withOutput (session slow) (fun _ => throw (IO.userError "window")) (log := log)
        pure ""
      catch e => pure (toString e)
    check s!"an error of the program itself is passed on once, found '{error}'"
      (error == "window" && (← asked.get) == #[GUI.Sound.start, .stop id false])

/-- Samples of the tone at given places, worked out by hand from the description of
`Hello.toneSample`: the start, both sides of the top (sample 25, 26), of the fall through 0
(50, 51) and of the bottom (75, 76), the end of the first wave (100, 101), the first sample of
the repeat (2205) and the last sample of the second (44099). -/
private def samples : List (Nat × Int) :=
  [(0, 0), (1, 352), (2, 704), (3, 1056), (4, 1408), (25, 8800), (26, 8488), (50, 40),
   (51, -312), (75, -8760), (76, -8528), (100, -80), (101, 272), (2205, 0), (44099, -352)]

/-- The tone is the documented triangle wave: the samples written out by hand; over one second
every sample is a multiple of 8, the highest is 8816 and the lowest −8816 (inside the peak
8820); the wave rises through 0 exactly 440 times; it repeats after 2205 samples. -/
def tone : Case where
  name := "audio.tone"
  run := do
    check "44100 samples a second, two bytes a sample"
      (GUI.Sound.sampleRate == 44100 && GUI.Sound.bytesPerSample == 2)
    check "a 440 Hz tone with peak 8820" (Hello.toneHz == 440 && Hello.tonePeak == 8820)
    for (n, sample) in samples do
      let found := Hello.toneSample n
      check s!"sample {n} of the tone is {sample}, found {found}" (found == sample)
    let second := (List.range GUI.Sound.sampleRate).map Hello.toneSample
    check "every sample is a multiple of 8" (second.all (· % 8 == 0))
    let highest := second.foldl max 0
    let lowest := second.foldl min 0
    check s!"the highest sample is 8816 and the lowest -8816, found {highest} and {lowest}"
      (highest == 8816 && lowest == -8816)
    let rises := (List.range GUI.Sound.sampleRate).countP fun n =>
      Hello.toneSample n < 0 && Hello.toneSample (n + 1) ≥ 0
    check s!"the wave rises through 0 exactly 440 times in one second, found {rises}"
      (rises == 440)
    check "the tone repeats after 2205 samples"
      ((List.range 2205).all fun n => Hello.toneSample n == Hello.toneSample (n + 2205))

/-- The 16-bit number in two bytes, low byte first, as a signed sample. -/
private def sampleOf (low high : UInt8) : Int :=
  let u := low.toNat + 256 * high.toNat
  if u < 32768 then u else (u : Int) - 65536

/-- The bytes `--tone` sends: one second is 88 200 bytes; the first samples as bytes written
out by hand; every two bytes are their sample, low byte first; and the 60 pieces of 1470 bytes,
one after the other, are exactly that second. -/
def pieces : Case where
  name := "audio.pieces"
  run := do
    let second := Hello.toneBytes 0 GUI.Sound.sampleRate
    check s!"one second of the tone is 88200 bytes, found {second.size}" (second.size == 88200)
    check "samples 0 to 3 (0, 352, 704, 1056) are the bytes 00 00 60 01 C0 02 20 04"
      (second.extract 0 8 == ByteArray.mk #[0x00, 0x00, 0x60, 0x01, 0xC0, 0x02, 0x20, 0x04])
    check "sample 51 (-312) is the bytes C8 FE"
      (second.extract 102 104 == ByteArray.mk #[0xC8, 0xFE])
    for n in [:GUI.Sound.sampleRate] do
      let found := sampleOf second[2 * n]! second[2 * n + 1]!
      check s!"bytes {2 * n} and {2 * n + 1} are sample {n}, found {found}"
        (found == Hello.toneSample n)
    check "the tone is played as 60 pieces of 735 samples"
      (Hello.tonePieces == 60 && Hello.tonePieceSamples == 735)
    let mut joined := ByteArray.emptyWithCapacity second.size
    for k in [:Hello.tonePieces] do
      let piece := Hello.tonePiece k
      check s!"piece {k} is 1470 bytes, found {piece.size}" (piece.size == 1470)
      joined := joined ++ piece
    check "the 60 pieces in a row are the one second" (joined == second)

end GUITest.Sound
