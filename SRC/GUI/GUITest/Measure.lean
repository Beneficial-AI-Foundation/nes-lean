import GUI.Measure
import GUITest.Frames

/-!
# Tests of `GUI.Measure`: what `leannes --measure` computes and prints

No test runs the app on a display. `measure.toolkit` times the toolkit for a few pictures without the
menu bar, where lean-gtk copies pixels: that is quick. It checks no time, only that the
pictures drawn are those of the game, which `GUI.Measure.toolkit` itself compares.
-/

namespace GUITest.Measure

open GUI.Measure

/-- The two options, their limits, and arguments that are for `GUI.Main`. -/
def options : Case where
  name := "measure.options"
  run := do
    let found := fun (args : List String) => (parse args).map (·.toOption)
    let cases : List (List String × Option (Option Request)) := [
      (["--measure", "a b.nes", "3", "60"], some (some (.app "a b.nes" 3 60))),
      (["--measure-toolkit", "g", "4"], some (some (.toolkit "g" 4))),
      (["--measure", "g", "0", "60"], some none), (["--measure", "g", "5", "60"], some none),
      (["--measure", "g", "x", "60"], some none), (["--measure", "g", "1", "0"], some none),
      (["--measure", "g", "1", "3601"], some none), (["--measure", "g", "1"], some none),
      (["--measure"], some none), (["--measure-toolkit", "g"], some none),
      ([], none), (["--help"], none), (["g.nes"], none), (["--selftest", "g", "1", "o"], none)]
    for (args, wanted) in cases do
      check s!"{args} is {repr wanted}, found {repr (found args)}" (found args == wanted)

/-- The arithmetic of a run: one that keeps up, one that does not, and the line for it. -/
def arithmetic : Case where
  name := "measure.arithmetic"
  run := do
    check "decimals" (decimal 5 4 3 == "1.250" && decimal 1 100 3 == "0.010" && decimal 1 0 1 == "0.0")
    check "the median" (median #[5, 1, 3] == 3 && median #[4, 1, 3, 2] == 2 && median #[] == 0)
    -- 60 seconds: 3605.928 frames are due after the first message, which ran one.
    let second := 1000000000
    let watch : Watch := (({} : Watch).add (7 * second) ⟨5, 1, 0, 1⟩).add (67 * second) ⟨3610, 3606, 0, 2⟩
    let s := summary 3 watch 3607 (60 * second)
    check s!"all frames were run, found {repr s}"
      (s == { size := 3, elapsed := 60 * second, due := 3605, run := 3605, counted := 0
              messages := 3605, changed := 1, longest := 60 * second, pictures := 3607
              span := 60 * second } && s.dropped == 0)
    let watch := [(0, ⟨1, 0, 0, 0⟩), (400, ⟨2, 2, 4, 1⟩), (1000, ⟨3, 4, 8, 2⟩)].foldl
      (fun (w : Watch) (t, tally) => w.add (t * 1000000) tally) {}
    let s := summary 2 watch 3 (2 * second)
    let line := "measure: size=2 elapsed_ms=1000.000 due=60 run=4 dropped=56 \
      dropped_by_app_clock=8 messages=2 changed=2 longest_gap_ms=600.000 pictures=3 \
      pictures_over_ms=2000.000 pictures_per_s=1.000 sound=off"
    check s!"\"{line}\", found \"{s.line}\"" (s.line == line)

/-- The probe of the toolkit draws the pictures of nes15 and counts what it timed. Needs the test
data. -/
def toolkit : Case where
  name := "measure.toolkit"
  run := IO.FS.withTempDir fun dir => do
    let game := (dir / "test.nes").toString
    IO.FS.writeBinFile game (← Frames.nes15)
    let t ← GUI.Measure.toolkit game .mac 1 2
    check s!"two pictures of some frames, found {t.steps.size} of {t.frames.size}"
      (t.steps.size == 2 && t.pictures.size == 2 && t.frames.size ≥ 3)
    let t ← GUI.Measure.toolkit game .mac 1 1 (scale := 2)
    check "one with two pixels a point" (t.steps.size == 1)
    let stills ← GUI.Measure.stills game 1 1
    check s!"the still pictures, found {stills}"
      (stills.map (·.1) == ["start", "start+keys", "paused", "game+about"])
    let same := GUI.Measure.enlarged ⟨Array.replicate (3 * 256 * 240) 7⟩ 2
    check "an enlarged picture" (same.size == 4 * 512 * 480 && same[0]! == 7 && same[3]! == 255)

end GUITest.Measure
