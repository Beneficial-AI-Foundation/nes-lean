import GUI.App
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Delta

/-!
# Lemmas for `GUI.Spec.Frame`

Facts about single functions of the window, needed by the proofs of `GUI.Spec.Frame`. What is
claimed about the window is stated there; nothing here needs to be read for it.
-/

namespace GUI.Spec

open LeanGtk

/-! ## The pad -/

/-- Looking at the clock twice at the same time is looking once. -/
theorem button_settle_settle (b : Pad.ButtonState) (now : Instant) :
    (b.settle now).settle now = b.settle now := by
  obtain ⟨hold, latched⟩ := b
  rcases hold with _ | _ | (_ | since)
  · rfl
  · rfl
  · simp [Pad.ButtonState.settle, Pad.releaseDelay]
  · by_cases h : now - since ≥ Pad.releaseDelay <;> simp [Pad.ButtonState.settle, h]

/-- The same for the whole pad. -/
theorem settle_settle (pad : Pad.State) (now : Instant) :
    (pad.settle now).settle now = pad.settle now := by
  simp [Pad.State.settle, Pad.State.map, button_settle_settle]

/-- A poll looks at the clock itself, so a look just before it changes nothing. -/
theorem poll_settle (pad : Pad.State) (now : Instant) :
    (pad.settle now).poll now = pad.poll now := by
  simp only [Pad.State.poll, settle_settle]

/-- The bits of the pad's word, from what is seen of each button. -/
theorem word_bits (seen : Pad.Button → Bool) :
    let word := Pad.cancelOpposites (Pad.Button.all.foldl (fun bits button =>
      if seen button then bits ||| button.bit else bits) 0)
    word &&& 0xFFFFFF00 = 0 ∧
    (word &&& 0x01 != 0) = seen .a ∧ (word &&& 0x02 != 0) = seen .b ∧
    (word &&& 0x04 != 0) = seen .select ∧ (word &&& 0x08 != 0) = seen .start ∧
    (word &&& 0x10 != 0) = (seen .up && !seen .down) ∧
    (word &&& 0x20 != 0) = (seen .down && !seen .up) ∧
    (word &&& 0x40 != 0) = (seen .left && !seen .right) ∧
    (word &&& 0x80 != 0) = (seen .right && !seen .left) := by
  simp only [Pad.Button.all, List.foldl_cons, List.foldl_nil]
  generalize seen .a = a, seen .b = b, seen .select = select, seen .start = start,
    seen .up = up, seen .down = down, seen .left = left, seen .right = right
  revert a b select start up down left right
  decide

/-! ## The clock -/

/-- Time in billionths of a frame never goes back when the time does not. -/
theorem frameUnits_mono {s t : Instant} (h : s ≤ t) : Pace.frameUnits s ≤ Pace.frameUnits t :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Of two times the later one is the later one in billionths of a frame. -/
theorem frameUnits_max (s t : Instant) :
    Pace.frameUnits (max s t) = max (Pace.frameUnits s) (Pace.frameUnits t) := by
  rcases Nat.le_total s t with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (frameUnits_mono h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (frameUnits_mono h)]

/-- The first time only sets the starting point. -/
theorem clock_first (time : Instant) :
    Pace.Clock.advance {} time = (⟨⟨some (Pace.frameUnits time), 0⟩, 0⟩, 0) := by
  have zero : ∀ units : Nat, GameLoop.Clock.advance {} { hz := 1, cap := Pace.cap } ⟨units, 0⟩ =
      ⟨⟨some units, 0⟩, 0, 0⟩ := by
    simp [GameLoop.Clock.advance]
  simp only [Pace.Clock.advance, zero]

/-- One step of a clock that has a starting point: the last time moves to the later of the two, and
the time between them is in the frames to run, the frames dropped and the part left over. -/
theorem clock_step (last fraction dropped time : Nat) :
    let next := Pace.Clock.advance ⟨⟨some last, fraction⟩, dropped⟩ time
    next.1.loop.last = some (max last (Pace.frameUnits time)) ∧
    (next.2 + next.1.dropped) * 1000000000 + next.1.loop.fraction =
      dropped * 1000000000 + fraction + (max last (Pace.frameUnits time) - last) := by
  refine ⟨rfl, ?_⟩
  simp only [Pace.Clock.advance, GameLoop.Clock.advance, Option.getD_some, Pace.cap]
  omega

/-- The part of a frame left over is less than a frame. -/
theorem fraction_lt (c : Pace.Clock) (time : Instant) :
    (c.advance time).1.loop.fraction < 1000000000 :=
  Nat.mod_lt _ (by decide)

/-- One step of the clock (`sum`) and the steps after it (`rest`) add up. `unit` is a frame in the
clock's units; the proof does not need its value. -/
theorem add_up {unit first a b c n ran : Nat}
    {fraction fraction' fraction'' dropped dropped' dropped'' : Nat}
    (start : first ≤ a) (later : a ≤ b)
    (sum : (n + dropped') * unit + fraction' = dropped * unit + fraction + (b - a))
    (rest : (ran + dropped'') * unit + fraction'' + (b - first) =
      dropped' * unit + fraction' + (c - first)) :
    (n + ran + dropped'') * unit + fraction'' + (a - first) =
      dropped * unit + fraction + (c - first) := by
  simp only [Nat.add_mul] at *
  omega

/-- Whole frames in a time: what is left over is less than a frame. -/
theorem whole_frames {unit frames fraction time : Nat} (small : fraction < unit)
    (sum : frames * unit + fraction = time) : frames = time / unit := by
  subst sum
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt small), Nat.div_eq_of_lt small,
    Nat.add_zero]

/-! ## The file part -/

/-- The session that a message for the file part loads, if it loads one: only the reply to the
latest request does, with a file that is not too long and that the emulator accepts. -/
def loadedBy (msg : Files.Msg) (s : Files.State) : Option Play.Session :=
  match msg with
  | .reply (.read grant result) =>
    if s.reading = some grant then (Files.loadBytes result).toOption else none
  | _ => none

/-- The session of an outcome of the file part. -/
def outcomeSession : Files.Outcome → Option Play.Session
  | .none => none
  | .loaded session _ => some session

/-- Unfold the private functions of `GUI.Files` in the goal, whose names cannot be written here.
The kernel checks the step like any other. -/
local elab "unfold_private" : tactic => Lean.Elab.Tactic.liftMetaTactic fun goal => do
  let env ← Lean.getEnv
  let target ← Lean.Meta.deltaExpand (← goal.getType) fun name =>
    Lean.isPrivateName name && !Lean.Meta.isMatcherCore env name
  return [← goal.replaceTargetDefEq target]

/-- `Files.update` hands over a session in the case of `loadedBy` and in no other. -/
theorem files_outcome (msg : Files.Msg) (s : Files.State) :
    outcomeSession (Files.update msg s).outcome = loadedBy msg s := by
  cases msg with
  | reply answer =>
    cases answer with
    | listed ticket entries =>
      simp only [Files.update, loadedBy]
      unfold_private
      (repeat' split) <;> rfl
    | asked number answer =>
      simp only [Files.update, loadedBy]
      unfold_private
      try dsimp only
      (repeat' split) <;> rfl
    | read grant result =>
      by_cases h : s.reading = some grant
      · simp only [Files.update, loadedBy, h, bne_self_eq_false, Bool.false_eq_true, ite_false,
          ite_true]
        cases Files.loadBytes result <;> rfl
      · simp [Files.update, loadedBy, h, outcomeSession]
  | _ =>
    simp only [Files.update, loadedBy]
    unfold_private
    try dsimp only
    (repeat' split) <;> rfl

end GUI.Spec
