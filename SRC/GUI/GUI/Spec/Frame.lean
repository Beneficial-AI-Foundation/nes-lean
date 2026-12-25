import GUI.App
import GUI.Spec.Lemmas

/-!
# One frame of the app is one frame of the emulator (GUI_PLAN.md D-e; decision D23)

What is proved here is about the functions that the app runs: `GUI.App.update`, and through it
`GUI.App.frame`, `GUI.Shell.frame`, `Game.advance`, `GUI.Pace.run`, `GUI.Shell.poll`,
`GUI.Pad.State.poll` and `GUI.Pace.Clock.advance`. There is no second model of them.
`Play.frame`, one frame of the emulator, is never unfolded: the theorems say which calls of it are
made, with which buttons, and what is done with the result.

| Claim | Theorem |
|---|---|
| A frame message runs `Play.frame` once per due frame, at most twice, and hands on that session's picture and sound | `frame_running` |
| What the buttons of a frame are | `word_buttons`, `word_reset`, `seen_after_poll` |
| While paused, or without a game, nothing moves | `frame_paused`, `frame_no_game` |
| Any other message keeps the session, unless it loads a game | `other_message`, `session_changes_only` |
| At most two frames are due, for every clock and time | `due_le` |
| Frames run and frames dropped add up to the time that has passed | `frames_accounted`, `frames_accounted_of_ordered` |
| The same for any number of frame messages | `frames_running` |
| The case "a frame is due" exists | `due_one`, `due_two`, `session_exists` |

Not covered: the C code of the sound output, the operating system, lean-gtk's drawing and runtime
(that a frame message comes, and with the right time), the effect handler of `GUI.Main`, the
compiler, and pacing in real time. That `Play.frame` is a right NES is the subject of the specs in
`SRC/LEAN`, not of this file. This is not a spec of `specs.csv`.
-/

namespace GUI.Spec

open LeanGtk

-- Lean does not look inside `Play.frame` in this file.
attribute [local irreducible] Play.frame

/-! ## The emulator called directly -/

/-- The emulator without a window: `Play.frame` once for each word of `keys`, in order. -/
def direct (session : Play.Session) (keys : List UInt32) : Play.Session :=
  keys.foldl Play.frame session

/-- The sound of each frame of the direct run: `Play.pcm` of the session after that frame. -/
def sounds (session : Play.Session) : List UInt32 → List ByteArray
  | [] => []
  | word :: rest =>
    Play.pcm (Play.frame session word) :: sounds (Play.frame session word) rest

/-- Pieces of sound put together, in order. -/
def joined (pieces : List ByteArray) : ByteArray := pieces.foldl (· ++ ·) .empty

/-! ## The buttons of the frames that are due -/

/-- How many frames are due at time `now`: the answer of the game's clock. -/
def due (now : Instant) (game : Shell.Game) : Nat := (game.clock.advance now).2

/-- The words given to `Play.frame` for `n` frames at time `now`: each is the pad's poll, which
uses up the waiting taps. The first one also has bit 9, the console's reset button, if a reset was
waiting. `word_buttons` says what a poll is. -/
def words (now : Instant) : Nat → Pad.State → (reset : Bool) → List UInt32
  | 0, _, _ => []
  | n + 1, pad, reset =>
    let (buttons, pad) := pad.poll now
    (if reset then buttons ||| 0x200 else buttons) :: words now n pad false

/-- The pad after `n` polls at time `now`. -/
def polled (now : Instant) : Nat → Pad.State → Pad.State
  | 0, pad => pad
  | n + 1, pad => polled now n (pad.poll now).2

/-- Whether a button is held at time `now`: pressed, or let go less than 30 ms ago (or at a time
not known yet), which may be a key that repeats. -/
def held (button : Pad.ButtonState) (now : Instant) : Bool :=
  match button.hold with
  | .up => false
  | .down | .releasing none => true
  | .releasing (some since) => now - since < Pad.releaseDelay

/-- Whether a frame at time `now` sees a button: it is held, or it was tapped since the last
poll. -/
def seen (pad : Pad.State) (now : Instant) (button : Pad.Button) : Bool :=
  (pad.get button).latched || held (pad.get button) now

/-- The opposite direction, for a button of the control pad. -/
def opposite : Pad.Button → Option Pad.Button
  | .up => some .down
  | .down => some .up
  | .left => some .right
  | .right => some .left
  | _ => none

/-- A poll in terms of `seen`. -/
private theorem poll_word (pad : Pad.State) (now : Instant) :
    (pad.poll now).1 = Pad.cancelOpposites (Pad.Button.all.foldl (fun bits button =>
      if seen pad now button then bits ||| button.bit else bits) 0) := by
  have one : ∀ b : Pad.ButtonState, (b.settle now).pressed = (b.latched || held b now) := by
    intro b
    obtain ⟨hold, latched⟩ := b
    rcases hold with _ | _ | (_ | since)
    · rfl
    · rfl
    · rfl
    · by_cases h : now - since ≥ Pad.releaseDelay
      · simp [Pad.ButtonState.settle, Pad.ButtonState.pressed, held, h, Nat.not_lt.2 h]
      · have less := Nat.lt_of_not_le h
        simp only [Pad.ButtonState.settle, Pad.ButtonState.pressed, held, h, ite_false, less,
          decide_true]
        rfl
  have all : ∀ button, ((pad.settle now).get button).pressed = seen pad now button := by
    intro button
    cases button <;> exact one _
  simp only [Pad.State.poll, Pad.State.pressed, all]

/-- **The word of a poll.** For every pad and time, the bit of a button is set exactly if the
button is seen (held, or tapped since the last poll) and the opposite direction is not. -/
theorem word_buttons (pad : Pad.State) (now : Instant) (button : Pad.Button) :
    ((pad.poll now).1 &&& button.bit != 0) =
      (seen pad now button && !(opposite button).any (seen pad now)) := by
  rw [poll_word]
  obtain ⟨-, a, b, select, start, up, down, left, right⟩ := word_bits (seen pad now)
  cases button <;> simp_all [Pad.Button.bit, opposite]

/-- A poll has no bit besides those of the eight buttons. So bit 9, the reset button, is in a word
of `words` only where `words` puts it. -/
theorem word_reset (pad : Pad.State) (now : Instant) :
    (pad.poll now).1 &&& 0xFFFFFF00 = 0 := by
  rw [poll_word]
  exact (word_bits (seen pad now)).1

/-- After a poll the taps are used up: a second frame at the same time sees the buttons that are
held, and no others. -/
theorem seen_after_poll (pad : Pad.State) (now : Instant) (button : Pad.Button) :
    seen (pad.poll now).2 now button = held (pad.get button) now := by
  have one : ∀ b : Pad.ButtonState,
      held { b.settle now with latched := false } now = held b now := by
    intro b
    obtain ⟨hold, latched⟩ := b
    rcases hold with _ | _ | (_ | since)
    · rfl
    · rfl
    · simp [Pad.ButtonState.settle, held, Pad.releaseDelay]
    · by_cases h : now - since ≥ Pad.releaseDelay
      · simp [Pad.ButtonState.settle, held, h]
      · simp [Pad.ButtonState.settle, held, h]
  cases button <;> exact (Bool.false_or _).trans (one _)

/-! ## One frame message -/

/-- At most two frames are due, whatever the time. -/
theorem due_le (now : Instant) (game : Shell.Game) : due now game ≤ 2 :=
  Pace.Clock.advance_le_cap _ _

/-- There is one word for each frame. -/
theorem words_length (now : Instant) (n : Nat) (pad : Pad.State) (reset : Bool) :
    (words now n pad reset).length = n := by
  induction n generalizing pad reset with
  | zero => rfl
  | succ n ih => simp [words, ih]

/-- `Pace.run`, asked for `n` frames, is the direct run with the words of `n` polls. -/
private theorem run_eq (now : Instant) (n : Nat) (pad : Pad.State) (reset : Bool)
    (session : Play.Session) (sound : ByteArray) :
    Pace.run (Shell.poll now) n (pad, reset) session sound =
      { session := direct session (words now n pad reset)
        pad := (polled now n pad, reset && n == 0)
        sound := (sounds session (words now n pad reset)).foldl (· ++ ·) sound } := by
  induction n generalizing pad reset session sound with
  | zero => simp [Pace.run, words, polled, direct, sounds]
  | succ n ih =>
    simp only [Pace.run, Shell.poll, ih]
    simp [words, polled, direct, sounds, Play.pcm]

/-- A look at the clock before the polls does not change the words. -/
private theorem words_settle (now : Instant) (n : Nat) (pad : Pad.State) (reset : Bool) :
    words now n (pad.settle now) reset = words now n pad reset := by
  cases n <;> simp [words, poll_settle]

/-- `Game.advance`, from what the clock (`next`) and `Pace.run` (`ran`) answer. The proof takes care
that the kernel never has to compute with the clock, which would take it seconds. -/
private theorem advance_of (now : Instant) (game : Shell.Game) (pad pad' : Pad.State)
    (clock : Pace.Clock) (n : Nat) (session : Play.Session) (reset : Bool) (sound : ByteArray)
    (next : game.clock.advance now = (clock, n))
    (ran : Pace.run (Shell.poll now) n (pad, game.reset) game.session =
      ⟨session, (pad', reset), sound⟩) :
    game.advance now pad =
      ({ game with
          session, reset, clock
          picture := if n = 0 then game.picture else Shell.pictureOf session }, pad', sound) := by
  obtain ⟨old, picture, title, paused, waiting, before⟩ := game
  simp only at next ran
  rw [Shell.Game.advance.eq_1, next]
  dsimp (etaStruct := .none) only
  rw [ran]
  cases n <;> rfl

/-- `Shell.frame` for a game that runs, from what `Game.advance` answers. -/
private theorem shell_frame (now : Instant) (m : Shell.Model) (game : Shell.Game)
    (loaded : m.game = some game) (running : game.paused = false) :
    Shell.frame now m =
      let next := game.advance now (m.pad.settle now)
      ({ m with game := some next.1, pad := next.2.1 },
        if m.sound && !next.2.2.isEmpty then [.pcm next.2.2] else []) := by
  obtain ⟨_, pad, on, size, backend⟩ := m
  cases loaded
  refine (ite_eq_right (by rw [running]; decide)).trans ?_
  rcases game.advance now (pad.settle now) with ⟨game, pad, samples⟩
  rfl

/-- **One frame message, with a game that runs.** For every state `m` of the window with a game
that is not paused, and every frame message: with `n` the number of frames that the game's clock
says are due,

* `n` is at most 2, and there are `n` words of buttons;
* the new session is `Play.frame` applied once for each of the words, in order, to the old one;
* the new picture is that of the new session, or the old picture if no frame was due;
* the waiting reset is gone if a frame ran, and still waits if not;
* the clock and the pad are those after this message, and nothing else in the window changes;
* the effects are one `pcm` with the sound of these frames, in order, if the sound is on and there
  is any, and none otherwise.

The equation gives the whole new state, so there is nothing that it leaves open. -/
theorem frame_running (info : FrameInfo) (m : App.Model) (game : Shell.Game)
    (loaded : m.shell.game = some game) (running : game.paused = false) :
    let n := due info.time game
    let keys := words info.time n m.shell.pad game.reset
    let session := direct game.session keys
    let sound := joined (sounds game.session keys)
    n ≤ 2 ∧ keys.length = n ∧
    App.update (.shell (.frame info)) m =
      ({ m with
          shell := { m.shell with
            pad := polled info.time n (m.shell.pad.settle info.time)
            game := some { game with
              session
              picture := if n = 0 then game.picture else Shell.pictureOf session
              reset := game.reset && n == 0
              clock := (game.clock.advance info.time).1 } } },
        if m.shell.sound && !sound.isEmpty then [.app (.shell (.pcm sound))] else []) := by
  refine ⟨due_le _ _, words_length _ _ _ _, ?_⟩
  have whole : App.update (.shell (.frame info)) m =
      ({ m with shell := (Shell.frame info.time m.shell).1 },
        (Shell.frame info.time m.shell).2.map (.app ∘ .shell)) := rfl
  rw [whole, shell_frame _ _ _ loaded running,
    advance_of _ _ _ _ _ _ _ _ _ rfl (run_eq _ _ _ _ _ _), words_settle]
  simp only [apply_ite (List.map _), List.map_cons, List.map_nil, Function.comp]
  rfl

/-! ## Paused, or no game -/

/-- **A frame message while the game is paused.** Only the pad looks at the clock (a key let go in
the pause is up when the game goes on). The game is the same: its session, its picture, its clock
and a waiting reset. There are no effects. -/
theorem frame_paused (info : FrameInfo) (m : App.Model) (game : Shell.Game)
    (loaded : m.shell.game = some game) (paused : game.paused = true) :
    App.update (.shell (.frame info)) m =
      ({ m with shell := { m.shell with pad := m.shell.pad.settle info.time } }, []) := by
  obtain ⟨⟨_, pad, on, size, backend⟩, start, files, menus, device, version⟩ := m
  cases loaded
  simp [App.update, App.frame, Shell.frame, paused]

/-- **A frame message without a game.** The same: only the pad looks at the clock. -/
theorem frame_no_game (info : FrameInfo) (m : App.Model) (empty : m.shell.game = none) :
    App.update (.shell (.frame info)) m =
      ({ m with shell := { m.shell with pad := m.shell.pad.settle info.time } }, []) := by
  obtain ⟨⟨_, pad, on, size, backend⟩, start, files, menus, device, version⟩ := m
  cases empty
  rfl

/-! ## Every other message -/

/-- The session in the window, if there is a game. -/
def sessionOf (m : App.Model) : Option Play.Session := m.shell.game.map (·.session)

/-- The session that a message loads, if it loads one: only the reply with the bytes of the file
asked for last does, if the file is not too long and `Play.load` accepts it (`Files.loadBytes`). -/
def loads (msg : App.Msg) (m : App.Model) : Option Play.Session :=
  match msg with
  | .files (.reply (.read grant result)) =>
    if m.files.reading = some grant then (Files.loadBytes result).toOption else none
  | _ => none

/-- `toFiles` puts in the session that the file part loaded, and otherwise keeps the old one. -/
private theorem toFiles_session (msg : Files.Msg) (m : App.Model) :
    sessionOf (App.toFiles msg m).1 = (loadedBy msg m.files).or (sessionOf m) := by
  rw [← files_outcome]
  unfold App.toFiles
  rcases Files.update msg m.files with ⟨files, effects, _ | ⟨session, title⟩⟩ <;> rfl

/-- A message for the game screen that is not a frame keeps the session. -/
private theorem toShell_session (msg : Shell.Msg) (m : App.Model)
    (other : ∀ info, msg ≠ .frame info) :
    sessionOf (App.toShell msg m).1 = sessionOf m := by
  obtain ⟨⟨game, pad, on, size, backend⟩, start, files, menus, device, version⟩ := m
  cases msg with
  | frame info => exact absurd rfl (other info)
  | size n => simp only [App.toShell, Shell.update]; split <;> rfl
  | _ => cases game <;> rfl

/-- A message for the start screen and the sheets keeps the session. -/
private theorem toStart_session (msg : Start.Msg) (m : App.Model) :
    sessionOf (App.toStart msg m).1 = sessionOf m := by
  unfold App.toStart
  rcases Start.update msg m.start with ⟨start, cmds, _ | ⟨token⟩⟩
  · rfl
  · exact toFiles_session .open _

/-- An entry of the menus keeps the session. -/
private theorem act_session (action : Menus.Action) (m : App.Model) :
    sessionOf (App.act action m).1 = sessionOf m := by
  cases action with
  | openGame => exact toFiles_session .open m
  | quit => rfl
  | keys | about =>
    simp only [App.act]
    split
    · rfl
    · exact toStart_session _ m
  | _ => exact toShell_session _ m (by intro _ h; cases h)

/-- A message for the menus keeps the session. -/
private theorem toMenus_session (msg : Menus.Msg) (m : App.Model) :
    sessionOf (App.toMenus msg m).1 = sessionOf m := by
  unfold App.toMenus
  rcases Menus.update m.status msg m.menus with ⟨menus, _ | action⟩
  · rfl
  · exact act_session action _

/-- A key keeps the session. -/
private theorem key_session (covered : Bool) (event : KeyEvent) (m : App.Model) :
    sessionOf (App.key covered event m).1 = sessionOf m := by
  unfold App.key
  split
  · split
    · next msg h =>
      have : msg = .close := by
        unfold Files.key at h
        split at h <;> simp_all
      subst this
      exact toFiles_session .close m
    · rfl
  · split
    · exact toMenus_session _ m
    · rfl

/-- **Every message that is not a frame message.** The session stays the same, unless the message
is the reply that loads a game; then it is the loaded one. This is for `App.update` as a whole:
keys, menus, sheets, the chooser, pause, reset, sound, size, and window events. -/
theorem other_message (msg : App.Msg) (m : App.Model)
    (other : ∀ info, msg ≠ .shell (.frame info)) :
    sessionOf (App.update msg m).1 = (loads msg m).or (sessionOf m) := by
  have handled : App.update msg m = App.handle msg m := by
    unfold App.update
    split
    · exact absurd rfl (other _)
    · rfl
  -- The release of the pad at the end of `handle` leaves the game alone.
  have release : ∀ (b : Bool) (r : App.Next),
      sessionOf (if (r.1.covered || r.1.asking) && !b then
        ({ r.1 with menus := {}, shell := { r.1.shell with pad := r.1.shell.pad.releaseAll } }, r.2)
        else (r.1, r.2)).1 = sessionOf r.1 := by
    intro b r
    split <;> rfl
  rw [handled]
  unfold App.handle
  refine (release _ _).trans ?_
  cases msg with
  | shell msg => exact toShell_session msg m (fun info h => other info (h ▸ rfl))
  | key covered event => exact key_session covered event m
  | start msg => exact toStart_session msg m
  | menus msg => exact toMenus_session msg m
  | files msg =>
    refine (toFiles_session msg m).trans ?_
    rcases msg with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> rfl

/-- **Only two things change the session**: a frame message with a frame due, for a game that is
not paused, and the reply that loads a game. -/
theorem session_changes_only (msg : App.Msg) (m : App.Model)
    (changed : sessionOf (App.update msg m).1 ≠ sessionOf m) :
    (∃ info game, msg = .shell (.frame info) ∧ m.shell.game = some game ∧
      game.paused = false ∧ 0 < due info.time game) ∨
    (∃ session, loads msg m = some session) := by
  by_cases h : ∃ info, msg = .shell (.frame info)
  · obtain ⟨info, rfl⟩ := h
    left
    cases loaded : m.shell.game with
    | none => exact absurd (by rw [frame_no_game info m loaded]; rfl) changed
    | some game =>
      cases paused : game.paused with
      | true => exact absurd (by rw [frame_paused info m game loaded paused]; rfl) changed
      | false =>
        refine ⟨info, game, rfl, rfl, paused, Nat.pos_of_ne_zero fun zero => changed ?_⟩
        rw [(frame_running info m game loaded paused).2.2]
        simp [sessionOf, zero, words, direct, loaded]
  · right
    have := other_message msg m (fun info e => h ⟨info, e⟩)
    cases l : loads msg m with
    | none => simp [l] at this; exact absurd this changed
    | some session => exact ⟨session, rfl⟩

/-! ## The clock -/

/-- The game's clock given one time after another: the clock at the end, and how many frames were
due in all. -/
def clockRun (clock : Pace.Clock) : List Instant → Pace.Clock × Nat
  | [] => (clock, 0)
  | time :: rest =>
    let (clock, n) := clock.advance time
    let (clock, more) := clockRun clock rest
    (clock, n + more)

/-- What `clockRun` keeps, from a clock with a starting point on. -/
private theorem clockRun_spec (times : List Instant) (latest : Instant)
    (first fraction dropped : Nat) (small : fraction < 1000000000)
    (start : first ≤ Pace.frameUnits latest) :
    let (clock, ran) := clockRun ⟨⟨some (Pace.frameUnits latest), fraction⟩, dropped⟩ times
    clock.loop.fraction < 1000000000 ∧
    (ran + clock.dropped) * 1000000000 + clock.loop.fraction + (Pace.frameUnits latest - first) =
      dropped * 1000000000 + fraction + (Pace.frameUnits (times.foldl max latest) - first) := by
  induction times generalizing latest fraction dropped with
  | nil => simp [clockRun, small]
  | cons time rest ih =>
    have step := clock_step (Pace.frameUnits latest) fraction dropped time
    have less := fraction_lt ⟨⟨some (Pace.frameUnits latest), fraction⟩, dropped⟩ time
    rw [← frameUnits_max] at step
    have later := frameUnits_mono (Nat.le_max_left latest time)
    simp only [clockRun, List.foldl_cons]
    generalize Pace.Clock.advance ⟨⟨some (Pace.frameUnits latest), fraction⟩, dropped⟩ time = r
      at step less
    obtain ⟨⟨⟨last, fraction'⟩, dropped'⟩, n⟩ := r
    obtain ⟨rfl, sum⟩ := step
    have := ih (max latest time) fraction' dropped' less (Nat.le_trans start later)
    refine ⟨this.1, ?_⟩
    exact add_up start later sum this.2

/-- **No frame is lost without being counted.** Start the game's clock and give it any times: the
frames that were due and the frames dropped add up to the whole frames (60.0988 a second) from the
first time to the latest one. `Pace.frameUnits` is time in billionths of a frame, rounded down. The
times need not be in order: one that goes back adds nothing. -/
theorem frames_accounted (first : Instant) (times : List Instant) :
    let (clock, ran) := clockRun {} (first :: times)
    ran + clock.dropped =
      (Pace.frameUnits (times.foldl max first) - Pace.frameUnits first) / 1000000000 := by
  obtain ⟨small, sum⟩ :=
    clockRun_spec times first (Pace.frameUnits first) 0 0 (by decide) (Nat.le_refl _)
  rw [Nat.sub_self, Nat.add_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at sum
  simp only [clockRun, clock_first, Nat.zero_add]
  exact whole_frames small sum

/-- Of times in order the latest is the last. -/
private theorem latest_of_ordered (first : Instant) (times : List Instant)
    (ordered : (first :: times).Pairwise (· ≤ ·)) :
    times.foldl max first = times.getLastD first := by
  induction times generalizing first with
  | nil => rfl
  | cons time rest ih =>
    rw [List.pairwise_cons] at ordered
    rw [List.foldl_cons, Nat.max_eq_right (ordered.1 time (by simp)), ih time ordered.2]
    cases rest <;> rfl

/-- The same for times in order, as lean-gtk gives them: up to the last one. -/
theorem frames_accounted_of_ordered (first : Instant) (times : List Instant)
    (ordered : (first :: times).Pairwise (· ≤ ·)) :
    let (clock, ran) := clockRun {} (first :: times)
    ran + clock.dropped =
      (Pace.frameUnits (times.getLastD first) - Pace.frameUnits first) / 1000000000 := by
  rw [← latest_of_ordered first times ordered]
  exact frames_accounted first times

/-! ## Any number of frame messages -/

/-- The window after some frame messages, one after another with no other message between them. -/
def afterFrames (m : App.Model) (infos : List FrameInfo) : App.Model :=
  infos.foldl (fun m info => (App.update (.shell (.frame info)) m).1) m

/-- The words of all the frames that some frame messages run: for each message those of `words`,
with the clock, the pad and the waiting reset as the message before left them. -/
def allWords (clock : Pace.Clock) (pad : Pad.State) (reset : Bool) : List FrameInfo → List UInt32
  | [] => []
  | info :: rest =>
    let (clock, n) := clock.advance info.time
    words info.time n pad reset ++
      allWords clock (polled info.time n (pad.settle info.time)) (reset && n == 0) rest

/-- **A whole run.** For a game that is not paused and any list of frame messages with no other
message between them: the session at the end is `Play.frame` applied once for each word of all
these messages, in order, to the session at the start. There are as many words as the clock said
frames were due (`frames_accounted` counts them), and the game still runs. -/
theorem frames_running (infos : List FrameInfo) (m : App.Model) (game : Shell.Game)
    (loaded : m.shell.game = some game) (running : game.paused = false) :
    let keys := allWords game.clock m.shell.pad game.reset infos
    let (clock, ran) := clockRun game.clock (infos.map (·.time))
    keys.length = ran ∧
    ∃ after, (afterFrames m infos).shell.game = some after ∧
      after.session = direct game.session keys ∧ after.clock = clock ∧ after.paused = false := by
  induction infos generalizing m game with
  | nil => exact ⟨rfl, game, loaded, rfl, rfl, running⟩
  | cons info rest ih =>
    have step := (frame_running info m game loaded running).2.2
    obtain ⟨length, after, h, session, clock, still⟩ :=
      ih (App.update (.shell (.frame info)) m).1 _ (congrArg (·.1.shell.game) step)
        (by exact running)
    rw [step] at length session
    simp only [due] at length session clock
    refine ⟨?_, after, h, ?_, clock, still⟩
    · simp only [allWords, List.length_append, words_length, length]
      rfl
    · simp only [session, allWords, direct, List.foldl_append]

/-! ## The claims are not empty -/

/-- A window with a game that runs, whose clock has seen time 0. -/
def example₀ (session : Play.Session) : App.Model where
  shell := { game := some (game session) }
  version := ""
where
  /-- The game in it. -/
  game (session : Play.Session) : Shell.Game :=
    { session, picture := none, title := "", clock := (Pace.Clock.advance {} 0).1 }

/-- One frame's time later one frame is due, and the message runs `Play.frame` once, with no
button. -/
theorem due_one (session : Play.Session) :
    due Pace.period (example₀.game session) = 1 ∧
    sessionOf (App.update (.shell (.frame ⟨Pace.period, 0⟩)) (example₀ session)).1 =
      some (Play.frame session 0) := by
  have one : due Pace.period (example₀.game session) = 1 :=
    (by decide : (Pace.Clock.advance (Pace.Clock.advance {} 0).1 Pace.period).2 = 1)
  have noButton : words Pace.period 1 {} false = [0] := by decide
  refine ⟨one, ?_⟩
  rw [(frame_running ⟨Pace.period, 0⟩ (example₀ session) _ rfl rfl).2.2]
  simp only [sessionOf, one, Option.map_some]
  exact congrArg (fun keys => some (direct session keys)) noButton

/-- Two frames' time later two are due, and it runs twice. -/
theorem due_two (session : Play.Session) :
    due (2 * Pace.period) (example₀.game session) = 2 ∧
    sessionOf (App.update (.shell (.frame ⟨2 * Pace.period, 0⟩)) (example₀ session)).1 =
      some (Play.frame (Play.frame session 0) 0) := by
  have two : due (2 * Pace.period) (example₀.game session) = 2 :=
    (by decide : (Pace.Clock.advance (Pace.Clock.advance {} 0).1 (2 * Pace.period)).2 = 2)
  have noButton : words (2 * Pace.period) 2 {} false = [0, 0] := by decide
  refine ⟨two, ?_⟩
  rw [(frame_running ⟨2 * Pace.period, 0⟩ (example₀ session) _ rfl rfl).2.2]
  simp only [sessionOf, two, Option.map_some]
  exact congrArg (fun keys => some (direct session keys)) noButton

/-- There is a session: a console just switched on, with a cartridge of one byte. -/
theorem session_exists : Nonempty Play.Session :=
  let header : Nes.Cart.Header :=
    { prgBanks := 0, chrBanks := 0, mapper := 0, submapper := 0, mirroring := default
      battery := false, trainer := false, consoleType := 0, nes2 := false, prgRamShift := 0
      prgNvramShift := 0, chrRamShift := 0, chrNvramShift := 0, timing := 0, systemType := 0
      miscRoms := 0, expansion := 0 }
  let ram := Nes.Ppu.zeroBytes 8192
  have size : ram.size = 8192 := by simp [ram, Nes.Ppu.zeroBytes, ← ByteArray.size_data]
  ⟨{ nes := .powerOn
        { rom := { header, prg := ⟨#[0]⟩, chr := .empty, prg_pos := by decide }
          st := { mapper := default, prgRam := ram, chrRam := ram
                  prgRam_size := size, chrRam_size := size } }
     ds := {}, rgb := .empty }⟩

end GUI.Spec
