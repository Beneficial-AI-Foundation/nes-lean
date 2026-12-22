import CODE.Play.Core
import LeanGtk.App.GameLoop

/-!
# When a frame of the game is due, and running it (GUI_PLAN.md D-e, section 4 row 2)

Two pure pieces for the shell's frame message:

* `Clock` turns the time of a frame message into the number of game frames that are due: at
  60.0988 a second, at most `cap` = 2 in one go, the rest dropped and counted.
* `run` applies `Play.frame` that many times, asking the pad for the buttons once per frame, and
  hands on the sound of every frame it ran.

## The rate

The rate is exactly 150247/2500 = 60.0988 frames a second, the figure of GUI_PLAN.md and of
`LeanGtk.NesShell.advance`. The Tcl/Tk app rounds the time of one frame to 16639267 ns, which is
the same rate to within 0.02 millionths. The real console's rate is 60.09881…, so a game here
falls behind a console by about one frame in 20 hours. The time is converted to billionths of a
frame before it reaches lean-gtk's `GameLoop.Clock`, so no rounding error adds up.

## Use in an update function

    let ⟨session, clock, pad, …⟩ := model
    let (clock, due) := clock.advance info.time
    let ⟨session, pad, sound⟩ := Pace.run poll due pad session

Take the model apart like this, so that nothing else refers to the session: `Play.frame` then
updates the console in place. With a second reference it copies the console every frame.
`GUITest.Ownership` checks the compiled code.
-/

namespace GUI.Pace

open LeanGtk

/-- At most this many frames of the game are run for one frame message. -/
def cap : Nat := 2

/-- Time in billionths of a game frame: nanoseconds times 150247/2500, rounded down. -/
def frameUnits (time : Instant) : Nat := time * 150247 / 2500

/-- The time of one game frame in nanoseconds, rounded up: frame `n` is due by `n * period`.
The shell should give it to lean-gtk as `Host.Config.interval`: the default there, 16666667 ns, is
longer than a frame of the game, so now and then a message would have to run two. -/
def period : Duration := 16639268

/-- The game's clock. Start with `{}`: the first message only sets the starting point. -/
structure Clock where
  /-- The last accepted time, in the units of `frameUnits`, and the part of a frame left over. -/
  loop : GameLoop.Clock := {}
  /-- Frames dropped so far because the computer was late. lean-gtk's host already shortens a
  long stall (to 100 ms by default), and what it cuts off is not in this count. -/
  dropped : Nat := 0
  deriving DecidableEq, Repr

/-- Take the time of a frame message (`FrameInfo.time`): the new clock, and how many frames to
run now. A time that stands still or goes back adds nothing. Whole frames beyond `cap` are
dropped and counted; the part of a frame left over is kept. -/
def Clock.advance (c : Clock) (time : Instant) : Clock × Nat :=
  let batch := c.loop.advance { hz := 1, cap } ⟨frameUnits time, 0⟩
  (⟨batch.clock, c.dropped + batch.dropped⟩, batch.steps)

/-- Set a new starting point at the next message, keeping the count of dropped frames. For the
end of a pause: the time of the pause is then not played. For a new game use `{}`. -/
def Clock.restart (c : Clock) : Clock := { c with loop := {} }

/-- No message runs more than `cap` frames. -/
theorem Clock.advance_le_cap (c : Clock) (time : Instant) : (c.advance time).2 ≤ cap :=
  GameLoop.Clock.bounded _ _ _

/-- What `run` leaves: `π` is the type of the pad's state. -/
structure Ran (π : Type) where
  /-- The session after the last frame; its picture is `session.rgb`. -/
  session : Play.Session
  /-- The pad after the last poll. -/
  pad : π
  /-- The sound of all the frames run, in order: 44.1 kHz, 16-bit little-endian, mono. A copy,
  so it can go into an effect without holding on to the session. -/
  sound : ByteArray

/-- Run `frames` frames of the game. `poll` is asked once before each frame for the `keys` of
`Play.frame` (bits 0 to 7 the buttons, bit 9 the console's reset button) and the pad's next
state. A poll that needs the time takes it beforehand: `run (Pad.poll · now)`. `sound` is put in
front of the sound of the frames. With 0 frames nothing is polled and nothing changes. -/
def run {π : Type} (poll : π → UInt32 × π) (frames : Nat) (pad : π) (session : Play.Session)
    (sound : ByteArray := .empty) : Ran π :=
  match frames with
  | 0 => { session, pad, sound }
  | n + 1 =>
    let (keys, pad) := poll pad
    let session := Play.frame session keys
    run poll n pad session (sound ++ session.ds.out)

end GUI.Pace
