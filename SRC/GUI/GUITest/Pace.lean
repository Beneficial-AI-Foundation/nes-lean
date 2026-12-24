import GUI.Pace
import GUITest.Kit

/-!
# Tests of `GUI.Pace`: the game's clock and running its frames

The clock's tests use made-up times. The tests of `run` play `game`, a tiny program written for
them, whose picture and sound depend on the buttons held.
-/

namespace GUITest.Pace

open GUI.Pace

/-- The 6502 program of `game`, at $C000. It turns on one square wave, then repeats: read the
eight buttons into $01, count in $00 and $02, turn the picture on with a colour tint chosen by A,
B and Select, and choose the pitch by the other buttons. -/
private def code : ByteArray := ByteArray.mk #[
  0x78, 0xD8, 0xA2, 0xFF, 0x9A,             -- SEI; CLD; LDX #$FF; TXS
  0xA9, 0x01, 0x8D, 0x15, 0x40,             -- square wave 1 on
  0xA9, 0xBF, 0x8D, 0x00, 0x40,             -- full, constant volume
  0xA9, 0x08, 0x8D, 0x03, 0x40,             -- high bits of the pitch 0, start
  -- loop, at $C014
  0xA9, 0x01, 0x8D, 0x16, 0x40, 0xA9, 0x00, 0x8D, 0x16, 0x40, -- latch the buttons
  0xA2, 0x08,                               -- LDX #8
  0xAD, 0x16, 0x40, 0x4A, 0x26, 0x01, 0xCA, 0xD0, 0xF7, -- eight times: read, shift into $01
  0xE6, 0x00, 0xD0, 0x02, 0xE6, 0x02,       -- count in $00 and $02
  0xA5, 0x01, 0x29, 0xE0, 0x09, 0x1E, 0x8D, 0x01, 0x20, -- picture on, tint by A, B, Select
  0xA5, 0x01, 0x09, 0x80, 0x8D, 0x02, 0x40, -- pitch by the other buttons
  0x4C, 0x14, 0xC0]                         -- JMP loop

/-- A game file (mapper 0, one 16 KiB program bank, one 8 KiB picture bank) with `code` and
striped tiles. Made here, so the tests need no test data. -/
def game : ByteArray :=
  let header := ByteArray.mk #[0x4E, 0x45, 0x53, 0x1A, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let zeros := ByteArray.mk (Array.replicate (16384 - 6 - code.size) 0)
  let vectors := ByteArray.mk #[0x00, 0xC0, 0x00, 0xC0, 0x00, 0xC0]
  header ++ code ++ zeros ++ vectors ++ ByteArray.mk (Array.replicate 8192 0x55)

/-- Feed the clock the times `n * step` for `n` below `count`; the clock and the frames run. -/
private def feed (count step : Nat) : Clock × Nat := Id.run do
  let mut clock : Clock := {}
  let mut ran := 0
  for n in [0:count] do
    let (next, due) := clock.advance (n * step)
    clock := next
    ran := ran + due
  return (clock, ran)

/-- 25 000 s of messages every 10 ms run exactly 25 000 · 60.0988 = 1 502 470 frames. -/
def rate : Case where
  name := "pace.rate"
  run := do
    let (clock, ran) := feed 2500001 10000000
    check s!"1502470 frames in 25000 s, found {ran}" (ran == 1502470)
    check s!"none dropped, found {clock.dropped}" (clock.dropped == 0)

/-- The part of a frame left over counts for the next message: a frame is due at the first
nanosecond at or after its exact time, whatever messages came between. -/
def fraction : Case where
  name := "pace.fraction"
  run := do
    let (clock, _) := ({} : Clock).advance 0
    let (early, due) := clock.advance (period - 1)
    check s!"nothing due 1 ns early, found {due}" (due == 0)
    check s!"one frame due on time, found {(early.advance period).2}" ((early.advance period).2 == 1)
    let thirds := (feed 7 (period / 3 + 1)).2
    check s!"six thirds of a frame are 2 frames, found {thirds}" (thirds == 2)
    -- 2500 s hold exactly 150247 frames; the last is due at that time and not before.
    let start := (({} : Clock).advance (2500000000000 - period)).1
    let (before, due) := start.advance 2499999999999
    check "the frame of an exact time is not early" (due == 0)
    check "the frame of an exact time is on time" ((before.advance 2500000000000).2 == 1)

/-- A late message runs 2 frames; the others are dropped, counted, and not made up later. -/
def capped : Case where
  name := "pace.cap"
  run := do
    let (clock, _) := ({} : Clock).advance 0
    let (two, due) := clock.advance (2 * period)
    check s!"2 frames late: 2 run, 0 dropped, found {due}, {two.dropped}"
      (due == 2 && two.dropped == 0)
    let (late, due) := clock.advance (7 * period)
    check s!"7 frames late: 2 run, 5 dropped, found {due}, {late.dropped}"
      (due == 2 && late.dropped == 5)
    let (next, due) := late.advance (8 * period)
    check s!"then 1 run, still 5 dropped, found {due}, {next.dropped}"
      (due == 1 && next.dropped == 5)
    let (again, due) := next.advance (11 * period)
    check s!"3 frames late: 2 run, 6 dropped in all, found {due}, {again.dropped}"
      (due == 2 && again.dropped == 6)

/-- The first message, however late in the day, only sets the starting point; `restart` makes
the next message a first one again and keeps the count of dropped frames. -/
def anchor : Case where
  name := "pace.anchor"
  run := do
    let start := 123456789012345
    let (clock, due) := ({} : Clock).advance start
    check s!"nothing due at the first message, found {due}, {clock.dropped} dropped"
      (due == 0 && clock.dropped == 0)
    let (clock, due) := clock.advance (start + 5 * period)
    check s!"2 due, 3 dropped after it, found {due}, {clock.dropped}"
      (due == 2 && clock.dropped == 3)
    let (clock, due) := clock.restart.advance (start + 1000 * period)
    check s!"nothing due after a restart, still 3 dropped, found {due}, {clock.dropped}"
      (due == 0 && clock.dropped == 3)
    let due := (clock.advance (start + 1001 * period)).2
    check s!"one frame later 1 due, found {due}" (due == 1)

/-- A time that stands still or goes back runs nothing, and the way back up to the latest time
is not counted twice. -/
def backwards : Case where
  name := "pace.backwards"
  run := do
    let (clock, _) := ({} : Clock).advance (10 * period)
    let (clock, _) := clock.advance (11 * period)
    let (same, due) := clock.advance (11 * period)
    check "a time that stands still changes nothing" (due == 0 && same == clock)
    let (back, due) := clock.advance (3 * period)
    check "a time that goes back changes nothing" (due == 0 && back == clock)
    let (again, due) := back.advance (11 * period)
    check "the time lost is not played again" (due == 0 && again == clock)
    check "time then goes on" ((again.advance (12 * period)).2 == 1)

/-- A pad for the tests: the polls made so far, and what each poll answers. The answers differ
in the tint of the picture and in the pitch. -/
private def poll (polls : Nat) : UInt32 × Nat :=
  (#[0x00, 0x11, 0x22, 0x84, 0x43, 0x25][polls % 6]!, polls + 1)

/-- A summary of a session that shows every difference these tests are after: work RAM, CPU cycles,
the picture and the last frame's sound. -/
private def seen (s : Play.Session) : List UInt8 × UInt64 × UInt64 × UInt64 :=
  (s.nes.ram.toList, s.nes.clkCpu, Nes.Frontend.fnv1a64 s.rgb, Nes.Frontend.fnv1a64 s.ds.out)

/-- `run` gives the session that `Play.frame` gives by hand with the same buttons, polls once
per frame, and with 0 frames does nothing. -/
def byHand : Case where
  name := "pace.byHand"
  run := do
    let mut ran := (⟨← get "game" (Play.load game), 0, .empty⟩ : Ran Nat)
    let mut hand ← get "game" (Play.load game)
    let mut polls := 0
    let mut pictures := []
    for frames in [1, 2, 0, 2, 1, 2] do
      ran := GUI.Pace.run poll frames ran.pad ran.session
      for _ in [0:frames] do
        hand := Play.frame hand (poll polls).1
        polls := polls + 1
        pictures := Nes.Frontend.fnv1a64 hand.rgb :: pictures
      check s!"{polls} polls, found {ran.pad}" (ran.pad == polls)
      check s!"the same session after {polls} frames" (seen ran.session == seen hand)
      check "no sound without a frame" (frames != 0 || ran.sound.isEmpty)
    check "the buttons change the picture" (pictures.eraseDups.length > 2)

/-- With 2 frames `run` hands on the sound of both, the first one first, after the sound it was
given; the session holds only the second frame's. -/
def sound : Case where
  name := "pace.sound"
  run := do
    let start := Play.frame (← get "game" (Play.load game)) 0
    let first := Play.frame start 0x11
    let second := Play.frame first 0x22
    check "both frames have sound, and not the same"
      (first.ds.out.size > 1000 && second.ds.out.size > 1000 && first.ds.out != second.ds.out)
    let ran := GUI.Pace.run poll 2 1 start
    check "the sound of both frames in order" (ran.sound == first.ds.out ++ second.ds.out)
    check "the session's own sound is the second frame's" (ran.session.ds.out == second.ds.out)
    let after := GUI.Pace.run poll 1 1 start first.ds.out
    check "the sound given comes first" (after.sound == first.ds.out ++ first.ds.out)

end GUITest.Pace
