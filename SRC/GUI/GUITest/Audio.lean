import GUI.Audio
import GUI.Hello
import GUITest.Kit

/-!
# Tests of `GUI.Audio`, and of the tone of `leannes-hello --tone`

No test opens the sound device: a developer's computer has one, and a test stays silent and
quick. So nothing in `gui-tests` calls `Audio.openDevice`, and the tests check what holds
without a device: `push` and `clear` do nothing and return, and the tone has the samples its
description gives. What a device receives is checked by running `leannes-hello --tone` against
an ALSA configuration that writes the samples to a file.
-/

namespace GUITest.Audio

open GUI

/-- Before any opening no device is ready, and `push` (a piece of the tone, an empty array, one
byte, three bytes) and `clear`, called again and again, return, open no device and leave the
pushed array as it was. -/
def closed : Case where
  name := "audio.closed"
  run := do
    check "no device is ready before any opening" (!(← Audio.ready))
    let piece := Hello.tonePiece 0
    for _ in [:3] do
      Audio.push piece
      Audio.push ByteArray.empty
      Audio.push (ByteArray.mk #[1])
      Audio.push (ByteArray.mk #[1, 2, 3])
      Audio.clear
      Audio.clear
    check "pushing and clearing opened no device" (!(← Audio.ready))
    check "the pushed samples are unchanged" (piece == Hello.tonePiece 0)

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
      (Audio.sampleRate == 44100 && Audio.bytesPerSample == 2)
    check "a 440 Hz tone with peak 8820" (Hello.toneHz == 440 && Hello.tonePeak == 8820)
    for (n, sample) in samples do
      let found := Hello.toneSample n
      check s!"sample {n} of the tone is {sample}, found {found}" (found == sample)
    let second := (List.range Audio.sampleRate).map Hello.toneSample
    check "every sample is a multiple of 8" (second.all (· % 8 == 0))
    let highest := second.foldl max 0
    let lowest := second.foldl min 0
    check s!"the highest sample is 8816 and the lowest -8816, found {highest} and {lowest}"
      (highest == 8816 && lowest == -8816)
    let rises := (List.range Audio.sampleRate).countP fun n =>
      Hello.toneSample n < 0 && Hello.toneSample (n + 1) ≥ 0
    check s!"the wave rises through 0 exactly 440 times in one second, found {rises}"
      (rises == 440)
    check "the tone repeats after 2205 samples"
      ((List.range 2205).all fun n => Hello.toneSample n == Hello.toneSample (n + 2205))

/-- The 16-bit number in two bytes, low byte first, as a signed sample. -/
private def sampleOf (low high : UInt8) : Int :=
  let u := low.toNat + 256 * high.toNat
  if u < 32768 then u else (u : Int) - 65536

/-- The bytes `--tone` pushes: one second is 88 200 bytes; the first samples as bytes written
out by hand; every two bytes are their sample, low byte first; and the 60 pieces of 1470 bytes,
one after the other, are exactly that second. -/
def pieces : Case where
  name := "audio.pieces"
  run := do
    let second := Hello.toneBytes 0 Audio.sampleRate
    check s!"one second of the tone is 88200 bytes, found {second.size}" (second.size == 88200)
    check "samples 0 to 3 (0, 352, 704, 1056) are the bytes 00 00 60 01 C0 02 20 04"
      (second.extract 0 8 == ByteArray.mk #[0x00, 0x00, 0x60, 0x01, 0xC0, 0x02, 0x20, 0x04])
    check "sample 51 (-312) is the bytes C8 FE"
      (second.extract 102 104 == ByteArray.mk #[0xC8, 0xFE])
    for n in [:Audio.sampleRate] do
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

end GUITest.Audio
