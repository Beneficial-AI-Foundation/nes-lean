import GUI.Main
import LeanGtk.Proofs.Security.Grants

/-!
# What LeanNES asks of the computer

What is proved here is about `GUI.Main.program`, the program that runs in the window on every system.
A theorem speaks of every run: any settings, and any messages in any order (`run`).

| Claim | Theorem |
|---|---|
| Every command is one of the app's own effects, or "quit": never the clipboard, a notification, a task, a drag, an announcement, or lean-gtk's own dialogs and links | `only_own_effects`, `only_two_capabilities` |
| Only the addresses in `Main.links` are opened, all https, and only on a gesture of the user after that link was pressed | `only_own_links` |
| Only files that somebody named are read: on the command line, by the system, in a file dialog, by a drop | `only_named_files` |
| Such effects exist, so the claims are not empty | `game_is_read`, `link_is_opened` |

The app's own effects (`Main.Fx`) are: play or drop sound, list a folder, read a file, open the system's
file dialog and look at it, and open a link.

Not covered:

* what carries the effects out: `Main.perform`, `Main.openAddress`, the C code, and the programs that they
  start. So this does not prove that the process does nothing else, for example on the network;
* what lean-gtk's runtime does by itself, and that it sends a message only when its cause has happened. The
  messages "the user pressed this" and "the user chose this file" are taken at their word;
* the names in a folder: the file chooser in the window lists the folders that it shows;
* the programs that wrap this one for measuring and testing.

This is not a spec of `specs.csv`.
-/

namespace GUI.Spec.Requests

open LeanGtk

/-- A command of the program. -/
abbrev Command := Cmd App.Msg Main.Fx

/-- The program after these messages, **the latest first**, and the commands that the latest one led to.
Without messages: the first state and the first commands. Every command of a run is in `(run s msgs).2`
for the messages up to it. -/
def run (s : App.Settings) : List App.Msg → Main.Model × List Command
  | [] => (Main.program s).init
  | msg :: before => (Main.program s).update msg (run s before).1

/-- The message names this file, in this state of the program. -/
def Names (m : Main.Model) (source : Files.Source) : App.Msg → Prop
  /- The system hands over a file. -/
  | .files (.load given) => source = given
  /- Files were dropped on the window: the first one. -/
  | .files (.dropped files) => ∃ first, files[0]? = some first ∧ source = .dropped first
  /- The user confirmed the selected file in the chooser of the window: a file that the chooser lists, in
  the folder that it shows. -/
  | .files (.choose input) => ∃ chooser choice entries,
      m.app.files.panel = .choosing chooser ∧
      input = .user chooser.ticket (.confirm chooser.name) ∧
      chooser.listing = .ready entries ∧ entries.contains ⟨chooser.name, .file⟩ = true ∧
      source = .chosen choice ∧ choice.path = FileChooser.child chooser.ticket.directory chooser.name
  /- The system's file dialog, the one that is open, answers with the user's choice. -/
  | .files (.reply (.asked number (.chosen path))) =>
      m.app.files.asking = some number ∧ source = .given path
  | _ => False

/-- Somebody named this file: it is the game that the program was started with, or one of the messages
names it. -/
def Named (s : App.Settings) (msgs : List App.Msg) (source : Files.Source) : Prop :=
  (∃ path, s.game = some path ∧ source = .given path) ∨
  ∃ later msg before, msgs = later ++ msg :: before ∧ Names (run s before).1 source msg

/-! ## The chooser in the window -/

/-- A chooser goes on with the dialog that it was started for. -/
private theorem step_dialog (c : FileChooser.State) (i : FileChooser.Input) (next : FileChooser.State)
    (r : Option FsRequest) (h : FileChooser.step c i = .active next r) :
    next.ticket.dialog = c.ticket.dialog := by
  unfold FileChooser.step at h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
    rfl
  injection h with h _
  subst h
  cases i with
  | reply ticket entries =>
    dsimp only
    repeat' split
    all_goals rfl
  | user ticket action =>
    dsimp only
    repeat' split
    all_goals rfl

/-- A new chooser is one for the given dialog. -/
private theorem start_dialog (dialog : DialogRequest) (folder : String) (o : FileChooser.Output)
    (h : FileChooser.start dialog folder = .ok o) :
    ∃ c r, o = .active c r ∧ c.ticket.dialog = dialog := by
  simp only [FileChooser.start, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨_, _, rfl, rfl⟩)

/-- The chooser of the window is for opening a file. -/
private def Opening (s : Files.State) : Prop :=
  ∀ chooser, s.panel = .choosing chooser → chooser.ticket.dialog.mode = .openFile

/-- What the file part reads after a message, in this state. -/
private def Reads (s : Files.State) (source : Files.Source) : Files.Msg → Prop
  | .load given => source = given
  | .dropped files => ∃ first, files[0]? = some first ∧ source = .dropped first
  | .choose input => ∃ chooser choice entries,
      s.panel = .choosing chooser ∧
      input = .user chooser.ticket (.confirm chooser.name) ∧
      chooser.listing = .ready entries ∧ entries.contains ⟨chooser.name, .file⟩ = true ∧
      source = .chosen choice ∧ choice.path = FileChooser.child chooser.ticket.directory chooser.name
  | .reply (.asked number (.chosen path)) => s.asking = some number ∧ source = .given path
  | _ => False

private theorem follow_step (s : Files.State) (o : FileChooser.Output)
    (mode : ∀ c r, o = .active c r → c.ticket.dialog.mode = .openFile) :
    Opening (Files.follow s o).state ∧
    ∀ grant, .read grant ∈ (Files.follow s o).effects →
      ∃ choice, o = .finished (some choice) ∧ grant.source = .chosen choice := by
  rcases o with ⟨c, r⟩ | _ | choice
  · refine ⟨fun chooser h => ?_, fun grant h => ?_⟩
    · cases h
      exact mode c r rfl
    · cases r <;> simp [Files.follow] at h
  · exact ⟨(by intro _ h; cases h), fun _ h => by simp [Files.follow] at h⟩
  · refine ⟨(by intro _ h; cases h), fun grant h => ⟨choice, rfl, ?_⟩⟩
    simp only [Files.follow, List.mem_singleton, Files.Fx.read.injEq] at h
    rw [h]

private theorem openChooser_step (s : Files.State) (inv : Opening s) :
    Opening (Files.openChooser s).state ∧
    ∀ grant, .read grant ∉ (Files.openChooser s).effects := by
  unfold Files.openChooser
  dsimp only
  split
  · next o h =>
    -- The chooser is one for opening a file, in the wanted folder or in "/".
    have good : ∃ c r, o = .active c r ∧ c.ticket.dialog.mode = .openFile := by
      have one (folder : String) (o : FileChooser.Output) (h : (do
          match ← FileChooser.start
            { id := s.next, mode := .openFile, title := "Open a NES Game" } folder with
          | .active chooser request =>
            return .active { chooser with parents := Files.parents folder } request
          | other => return other : Result FileChooser.Output) = .ok o) :
          ∃ c r, o = .active c r ∧ c.ticket.dialog.mode = .openFile := by
        cases started : FileChooser.start
            { id := s.next, mode := .openFile, title := "Open a NES Game" } folder with
        | error e => rw [started] at h; cases h
        | ok out =>
          obtain ⟨c, r, rfl, dialog⟩ := start_dialog _ _ _ started
          rw [started] at h
          cases h
          exact ⟨_, _, rfl, by rw [dialog]⟩
      simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch] at h
      split at h
      · next heq => first | (cases h; exact one _ _ heq) | exact one _ _ h
      · next heq => first | exact one _ _ h | (cases h; exact one _ _ heq)
    obtain ⟨c, r, rfl, mode⟩ := good
    have step := follow_step { s with next := s.next + 1, reading := none } (.active c r)
      (by intro _ _ e; cases e; exact mode)
    refine ⟨step.1, fun grant h => ?_⟩
    obtain ⟨_, e, _⟩ := step.2 grant h
    cases e
  · exact ⟨inv, by simp⟩

/-- One message to the file part: the chooser stays one for opening, and only what the message names is
read. -/
private theorem files_step (msg : Files.Msg) (s : Files.State) (inv : Opening s) :
    Opening (Files.update msg s).state ∧
    ∀ grant, .read grant ∈ (Files.update msg s).effects → Reads s grant.source msg := by
  have same : Opening s ∧ ∀ grant, Files.Fx.read grant ∈ ([] : List Files.Fx) → Reads s grant.source msg :=
    ⟨inv, by simp⟩
  have closed (t : Files.State) (h : t.panel = .closed) : Opening t := by
    intro _ e; rw [h] at e; cases e
  have reading (t : Files.State) (source : Files.Source) (h : Reads s source msg) :
      Opening (Files.read t source).state ∧
      ∀ grant, .read grant ∈ (Files.read t source).effects → Reads s grant.source msg := by
    refine ⟨closed _ rfl, fun grant e => ?_⟩
    simp only [Files.read, List.mem_singleton, Files.Fx.read.injEq] at e
    rw [e]; exact h
  cases msg with
  | load source => exact reading s source rfl
  | dropped files =>
    simp only [Files.update]
    split
    · next first h => exact reading s _ ⟨first, h, rfl⟩
    · exact same
  | «open» =>
    simp only [Files.update]
    split
    · exact ⟨(openChooser_step s inv).1, fun g h => absurd h ((openChooser_step s inv).2 g)⟩
    split
    · exact same
    · exact ⟨closed _ rfl, by simp⟩
  | look => exact ⟨inv, by simp [Files.update]⟩
  | close => exact ⟨closed _ rfl, by simp [Files.update]⟩
  | choose input =>
    simp only [Files.update]
    split
    · next chooser ticket action open_ =>
      have mode := inv chooser open_
      have step := follow_step s (FileChooser.step chooser (.user ticket action))
        fun c r h => by rw [step_dialog _ _ _ _ h]; exact mode
      refine ⟨step.1, fun grant h => ?_⟩
      obtain ⟨choice, done, source⟩ := step.2 grant h
      obtain ⟨confirm, -, dialog⟩ := (Proofs.chooser_grant.1 _ _ _).mp done
      obtain ⟨entries, ready, path⟩ := Proofs.chooser_path _ _ _ done
      rw [dialog, mode] at path
      exact ⟨chooser, choice, entries, open_, confirm, ready, path.2.2, source, path.1⟩
    · exact same
  | allFiles on =>
    simp only [Files.update]
    split
    · next chooser open_ =>
      have step := follow_step { s with allFiles := on }
        (FileChooser.step chooser (.user chooser.ticket .retry))
        fun c r h => by rw [step_dialog _ _ _ _ h]; exact inv chooser open_
      refine ⟨step.1, fun grant h => ?_⟩
      obtain ⟨choice, done, -⟩ := step.2 grant h
      have := ((Proofs.chooser_grant.1 _ _ _).mp done).1
      cases this
    · exact same
  | reply answer =>
    rcases answer with ⟨ticket, entries⟩ | ⟨grant, result⟩ | ⟨number, answer⟩
    · simp only [Files.update]
      split
      · next chooser open_ =>
        have step := follow_step s
          (FileChooser.step chooser (.reply ticket (entries.map (Files.visible s.allFiles))))
          fun c r h => by rw [step_dialog _ _ _ _ h]; exact inv chooser open_
        refine ⟨step.1, fun grant h => ?_⟩
        obtain ⟨choice, done, -⟩ := step.2 grant h
        have := ((Proofs.chooser_grant.1 _ _ _).mp done).1
        cases this
      · exact same
    · simp only [Files.update]
      split
      · exact same
      split
      · exact ⟨inv, by simp⟩
      · exact ⟨(by intro _ h; cases h), by simp⟩
    · simp only [Files.update]
      split
      · exact same
      next asked =>
      split
      · exact same
      · exact ⟨inv, by simp⟩
      · next => exact ⟨(openChooser_step { s with asking := none } inv).1, fun g h =>
          absurd h ((openChooser_step { s with asking := none } inv).2 g)⟩
      · next path => exact reading _ _ ⟨by simpa using asked, rfl⟩

/-! ## The parts together -/

/-- What the app has asked for after a message, before `Main.translate`. A read is named by the message, a
link was pressed just now. -/
private def Fine (m : App.Model) (msg : App.Msg) : Cmd App.Msg App.Fx → Prop
  | .app (.shell _) | .quit => True
  | .app (.files (.read grant)) => ∃ part, msg = .files part ∧ Reads m.files grant.source part
  | .app (.files _) => True
  | .openURI token address => ∃ event, msg = .start (.gesture event token) ∧
      Start.canPress event = true ∧ m.start.pending = some (.link address)
  | _ => False

private theorem shell_fine (msg : Shell.Msg) (m m₀ : App.Model) (at_ : App.Msg) :
    (App.toShell msg m).1.files = m.files ∧ (App.toShell msg m).1.start = m.start ∧
    ∀ cmd ∈ (App.toShell msg m).2, Fine m₀ at_ cmd := by
  refine ⟨rfl, rfl, fun cmd h => ?_⟩
  cases msg <;> simp only [App.toShell, Shell.update] at h
  all_goals grind [Fine]

/-- The states of the app in a run: the chooser is one for opening, and a pressed control was pressed by a
message. -/
private structure Good (msgs : List App.Msg) (m : App.Model) : Prop where
  opening : Opening m.files
  pressed : ∀ request, m.start.pending = some request → .start (.press request) ∈ msgs

/-- The file part's message, in a state `m` with the same file part and start screen as `m₀`. The message
of the app is `.files part`, or the file part's is `.open` or `.close`, which read nothing. -/
private theorem files_fine (part : Files.Msg) (msgs : List App.Msg) (m m₀ : App.Model) (at_ : App.Msg)
    (good : Good msgs m) (files : m.files = m₀.files)
    (from_ : at_ = .files part ∨ part = .open ∨ part = .close) :
    Good msgs (App.toFiles part m).1 ∧ ∀ cmd ∈ (App.toFiles part m).2, Fine m₀ at_ cmd := by
  have step := files_step part m.files good.opening
  have reads : ∀ fx ∈ (Files.update part m.files).effects, Fine m₀ at_ (.app (.files fx)) := by
    intro fx h
    cases fx with
    | read grant =>
      have named := step.2 grant h
      rcases from_ with rfl | rfl | rfl
      · exact ⟨part, rfl, files ▸ named⟩
      · exact named.elim
      · exact named.elim
    | _ => trivial
  unfold App.toFiles
  revert step reads
  rcases Files.update part m.files with ⟨files, effects, _ | ⟨session, title⟩⟩ <;> intro step reads
  · refine ⟨⟨step.1, fun request h => ?_⟩, fun cmd h => ?_⟩
    · dsimp only at h
      split at h
      · cases h
      · exact good.pressed request h
    · obtain ⟨fx, mem, rfl⟩ := List.mem_map.mp h
      exact reads fx mem
  · refine ⟨⟨step.1, fun request h => by cases h⟩, fun cmd h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨fx, _, rfl⟩ := List.mem_map.mp h
      trivial
    · obtain ⟨fx, mem, rfl⟩ := List.mem_map.mp h
      exact reads fx mem

/-- A message for the start screen: a gesture, or the entries Keys and About of the menus. -/
private theorem start_fine (part : Start.Msg) (msgs : List App.Msg) (m m₀ : App.Model) (at_ : App.Msg)
    (good : Good msgs m) (files : m.files = m₀.files) (start : m.start = m₀.start)
    (from_ : at_ = .start part ∨ ∃ panel, part = .show panel) :
    Good (at_ :: msgs) (App.toStart part m).1 ∧ ∀ cmd ∈ (App.toStart part m).2, Fine m₀ at_ cmd := by
  have more : Good (at_ :: msgs) m := ⟨good.opening, fun r h => .tail _ (good.pressed r h)⟩
  have idle (state : Start.State) (h : state.pending = none) :
      Good (at_ :: msgs) { m with start := state } := ⟨good.opening, fun r e => by simp [h] at e⟩
  cases part with
  | press request =>
    refine ⟨⟨good.opening, fun r h => ?_⟩, fun _ h => by cases h⟩
    rcases from_ with rfl | ⟨_, e⟩
    · cases h; exact .head _
    · cases e
  | «show» panel => exact ⟨idle _ rfl, fun _ h => by cases h⟩
  | close => exact ⟨idle _ rfl, fun _ h => by cases h⟩
  | gesture event token =>
    have at_eq : at_ = .start (.gesture event token) := by
      rcases from_ with h | ⟨_, e⟩
      · exact h
      · cases e
    unfold App.toStart Start.update
    dsimp only
    by_cases escape : Start.isEscape event = true
    · simp only [escape, ite_true]
      exact ⟨idle _ rfl, fun _ h => by cases h⟩
    by_cases press : Start.canPress event = true
    · simp only [escape, press, Bool.not_true, Bool.false_eq_true, ite_false]
      rcases pending : m.start.pending with _ | _ | address
      · exact ⟨idle _ rfl, fun _ h => by cases h⟩
      · have step := files_fine .open (at_ :: msgs) { m with start := { m.start with pending := none } } m₀
          at_ (idle _ rfl) files (.inr (.inl rfl))
        exact ⟨step.1, fun cmd h => step.2 cmd (by simpa using h)⟩
      · refine ⟨idle _ rfl, fun cmd h => ?_⟩
        rw [List.mem_singleton.mp h]
        exact ⟨event, at_eq, press, start ▸ pending⟩
    · simp only [escape, press, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨idle _ rfl, fun _ h => by cases h⟩

/-- An entry of the menus. -/
private theorem act_fine (action : Menus.Action) (msgs : List App.Msg) (m m₀ : App.Model) (at_ : App.Msg)
    (good : Good msgs m) (files : m.files = m₀.files) (start : m.start = m₀.start) :
    Good (at_ :: msgs) (App.act action m).1 ∧ ∀ cmd ∈ (App.act action m).2, Fine m₀ at_ cmd := by
  have more : Good (at_ :: msgs) m := ⟨good.opening, fun r h => .tail _ (good.pressed r h)⟩
  have shell (msg : Shell.Msg) : Good (at_ :: msgs) (App.toShell msg m).1 ∧
      ∀ cmd ∈ (App.toShell msg m).2, Fine m₀ at_ cmd :=
    have step := shell_fine msg m m₀ at_
    ⟨⟨step.1 ▸ more.opening, step.2.1 ▸ more.pressed⟩, step.2.2⟩
  cases action with
  | openGame => exact files_fine .open _ m m₀ at_ more files (.inr (.inl rfl))
  | quit => exact ⟨more, by simp [App.act, Fine]⟩
  | keys | about =>
    simp only [App.act]
    split
    · exact ⟨more, by simp⟩
    · exact start_fine _ msgs m m₀ at_ good files start (.inr ⟨_, rfl⟩)
  | _ => exact shell _

private theorem menus_fine (msg : Menus.Msg) (msgs : List App.Msg) (m : App.Model) (at_ : App.Msg)
    (good : Good msgs m) :
    Good (at_ :: msgs) (App.toMenus msg m).1 ∧ ∀ cmd ∈ (App.toMenus msg m).2, Fine m at_ cmd := by
  unfold App.toMenus
  rcases Menus.update m.status msg m.menus with ⟨menus, _ | action⟩
  · exact ⟨⟨good.opening, fun r h => .tail _ (good.pressed r h)⟩, by simp⟩
  · exact act_fine action msgs { m with menus } m at_ ⟨good.opening, good.pressed⟩ rfl rfl

/-- One message to the app. -/
private theorem app_fine (msg : App.Msg) (msgs : List App.Msg) (m : App.Model) (good : Good msgs m) :
    Good (msg :: msgs) (App.update msg m).1 ∧ ∀ cmd ∈ (App.update msg m).2, Fine m msg cmd := by
  have more : Good (msg :: msgs) m := ⟨good.opening, fun r h => .tail _ (good.pressed r h)⟩
  have handled : Good (msg :: msgs) (App.handle msg m).1 ∧
      ∀ cmd ∈ (App.handle msg m).2, Fine m msg cmd := by
    have inner : ∀ next : App.Next, Good (msg :: msgs) next.1 ∧ (∀ cmd ∈ next.2, Fine m msg cmd) →
        ∀ before : Bool, let r : App.Next := (if (next.1.covered || next.1.asking) && !before then
          ({ next.1 with menus := {}, shell := { next.1.shell with pad := next.1.shell.pad.releaseAll } },
            next.2) else next)
        Good (msg :: msgs) r.1 ∧ ∀ cmd ∈ r.2, Fine m msg cmd := by
      intro next h before
      dsimp only
      split
      · exact ⟨⟨h.1.opening, h.1.pressed⟩, h.2⟩
      · exact h
    cases msg with
    | shell part =>
      have step := shell_fine part m m (.shell part)
      exact inner (App.toShell part m) ⟨⟨step.1 ▸ more.opening, step.2.1 ▸ more.pressed⟩, step.2.2⟩ _
    | key covered event =>
      refine inner (App.key covered event m) ?_ _
      unfold App.key
      split
      · split
        · next part h =>
          have : part = .close := by
            unfold Files.key at h
            split at h <;> simp_all
          exact files_fine part _ m m _ more rfl (.inr (.inr this))
        · exact ⟨more, by simp⟩
      · split
        · exact menus_fine _ msgs m _ good
        · exact ⟨⟨more.opening, more.pressed⟩, by simp⟩
    | start part => exact inner (App.toStart part m) (start_fine part msgs m m _ good rfl rfl (.inl rfl)) _
    | files part => exact inner (App.toFiles part m) (files_fine part _ m m _ more rfl (.inl rfl)) _
    | menus part => exact inner (App.toMenus part m) (menus_fine part msgs m _ good) _
  unfold App.update
  split
  · next info =>
    refine ⟨⟨more.opening, more.pressed⟩, fun cmd h => ?_⟩
    obtain ⟨fx, _, rfl⟩ := List.mem_map.mp h
    trivial
  · exact handled

/-! ## The program -/

private theorem names_of_reads (m : Main.Model) (part : Files.Msg) (source : Files.Source)
    (h : Reads m.app.files source part) : Names m source (.files part) := by
  cases part with
  | reply answer =>
    rcases answer with _ | _ | ⟨number, _ | _ | _ | _⟩ <;> exact h
  | _ => exact h

/-- What holds of a command that the program gives after these messages. -/
private def Allowed (s : App.Settings) (msgs : List App.Msg) : Command → Prop
  | .app (.app (.files (.read grant))) => Named s msgs grant.source
  | .app (.app _) | .quit => True
  | .app (.openLink address) => Main.mayOpen address = true ∧ ∃ event token before,
      msgs = .start (.gesture event token) :: before ∧ Start.canPress event = true ∧
      .start (.press (.link address)) ∈ before
  | _ => False

/-- What holds of a command that waits for a new window. -/
private def Waits (s : App.Settings) (msgs : List App.Msg) (cmd : Command) : Prop :=
  Main.answered cmd = true ∧ Allowed s msgs cmd

private theorem named_later (s : App.Settings) (msg : App.Msg) (msgs : List App.Msg) (source : Files.Source)
    (h : Named s msgs source) : Named s (msg :: msgs) source := by
  rcases h with h | ⟨later, by_, before, rfl, h⟩
  · exact .inl h
  · exact .inr ⟨msg :: later, by_, before, rfl, h⟩

private theorem waits_later (s : App.Settings) (msg : App.Msg) (msgs : List App.Msg) (cmd : Command)
    (h : Waits s msgs cmd) : Waits s (msg :: msgs) cmd := by
  obtain ⟨answer, ok⟩ := h
  refine ⟨answer, ?_⟩
  unfold Main.answered at answer
  split at answer
  · next fx =>
    cases fx with
    | read grant => exact named_later s msg msgs _ ok
    | _ => trivial
  · cases answer

/-- `Main.translate` keeps what is fine. `named` turns a read of this message into a named one. -/
private theorem translate_allowed (s : App.Settings) (msgs before : List App.Msg) (msg : App.Msg)
    (m : App.Model) (good : Good before m) (cmds : List (Cmd App.Msg App.Fx))
    (fine : ∀ cmd ∈ cmds, Fine m msg cmd)
    (named : ∀ part source, msg = .files part → Reads m.files source part → Named s msgs source)
    (last : ∀ event token, msg = .start (.gesture event token) → msgs = msg :: before) (cmd : Command)
    (h : cmd ∈ cmds.filterMap (Main.translate (Main.gesture msg))) : Allowed s msgs cmd := by
  obtain ⟨from_, mem, eq⟩ := List.mem_filterMap.mp h
  have ok := fine from_ mem
  unfold Main.translate at eq
  split at eq
  · next token address =>
    split at eq
    · next allowed =>
      cases eq
      obtain ⟨event, rfl, press, pending⟩ := ok
      exact ⟨(Bool.and_eq_true _ _ ▸ allowed).2, event, token, before, last _ _ rfl, press,
        good.pressed _ pending⟩
    · cases eq
  · cases eq
    cases from_ with
    | app fx =>
      rcases fx with fx | fx
      · trivial
      · cases fx with
        | read grant =>
          obtain ⟨part, e, reads⟩ := ok
          exact named part _ e reads
        | _ => trivial
    | quit => trivial
    | openURI token address => rename_i other; exact (other _ _ rfl).elim
    | _ => exact ok.elim

/-- Every state of a run, and every command in it. -/
private theorem run_ok (s : App.Settings) (msgs : List App.Msg) :
    Good msgs (run s msgs).1.app ∧ (∀ cmd ∈ (run s msgs).1.held, Waits s msgs cmd) ∧
    ∀ cmd ∈ (run s msgs).2, Allowed s msgs cmd := by
  induction msgs with
  | nil =>
    refine ⟨?_, fun cmd h => (by cases h), ?_⟩
    all_goals
      simp only [run, Main.program, App.init]
      cases game : s.game with
      | none => first | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ | exact fun _ h => (by cases h)
      | some path =>
        dsimp only
        generalize start : (App.Model.mk _ _ _ _ _ _) = m
        have good : Good [] m := by
          subst start; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        have step := app_fine (App.openPath path) [] m good
        first
        | refine ⟨step.1.opening, fun r h => ?_⟩
          have := step.1.pressed r h
          simp [App.openPath] at this
        | exact translate_allowed s [] [] (App.openPath path) m good _ step.2
            (fun part source e reads => .inl ⟨path, game, by cases e; exact reads⟩)
            (fun _ _ e => by cases e)
  | cons msg before ih =>
    have names : ∀ source, Names (run s before).1 source msg → Named s (msg :: before) source :=
      fun source h => .inr ⟨[], msg, before, rfl, h⟩
    simp only [run, Main.program]
    revert ih names
    rcases run s before with ⟨⟨app, waiting, held⟩, _⟩
    rintro ⟨good, waits, -⟩ names
    have step := app_fine msg before app good
    have new := translate_allowed s (msg :: before) before msg app good _ step.2
      (fun part source e reads => names source (by subst e; exact names_of_reads _ part source reads))
      (fun _ _ _ => rfl)
    have old : ∀ cmd ∈ held, Waits s (msg :: before) cmd :=
      fun cmd h => waits_later s msg before cmd (waits cmd h)
    unfold Main.update
    dsimp only
    generalize (App.update msg app).2.filterMap (Main.translate (Main.gesture msg)) = cmds at new
    have kept : ∀ cmd ∈ held ++ cmds.filter Main.answered, Waits s (msg :: before) cmd := by
      intro cmd h
      rcases List.mem_append.mp h with h | h
      · exact old cmd h
      · have h := List.mem_filter.mp h
        exact ⟨h.2, new cmd h.1⟩
    have rest : ∀ cmd ∈ cmds.filter (!Main.answered ·), Allowed s (msg :: before) cmd :=
      fun cmd h => new cmd (List.mem_filter.mp h).1
    generalize (waiting && !_) = wait
    split
    · exact ⟨⟨step.1.opening, step.1.pressed⟩, kept, rest⟩
    split
    · exact ⟨step.1, kept, rest⟩
    · refine ⟨step.1, (by simp), fun cmd h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact (old cmd h).2
      · exact new cmd h

/-! ## The theorems -/

/-- **LeanNES asks for nothing but its own effects.** In every run, each command is an effect of the app
(`Main.Fx`: sound, files, links) or closes the program. -/
theorem only_own_effects (s : App.Settings) (msgs : List App.Msg) :
    ∀ cmd ∈ (run s msgs).2, (∃ fx, cmd = .app fx) ∨ cmd = .quit := by
  intro cmd h
  have ok := (run_ok s msgs).2.2 cmd h
  cases cmd with
  | app fx => exact .inl ⟨fx, rfl⟩
  | quit => exact .inr rfl
  | _ => exact ok.elim

/-- The same in lean-gtk's list of what a program may ask for: two of its 13 kinds. LeanNES never asks to
read or write the clipboard, to open an address through lean-gtk, for a notification, a dialog, a drag, a
task, a timer or an announcement. -/
theorem only_two_capabilities (s : App.Settings) (msgs : List App.Msg) :
    ∀ cmd ∈ (run s msgs).2, Capability.command cmd ∈ [Capability.appEffect, .shutdown] := by
  intro cmd h
  rcases only_own_effects s msgs cmd h with ⟨fx, rfl⟩ | rfl <;> simp [Capability.command]

/-- **LeanNES opens only its own links.** If a run asks to open an address, then it is one of the addresses
in `Main.links`, it begins with "https://", the latest message is a gesture of the user that can press a
control, and an earlier message said that the control of this very link was pressed. -/
theorem only_own_links (s : App.Settings) (msgs : List App.Msg) (address : String)
    (h : .app (.openLink address) ∈ (run s msgs).2) :
    address ∈ Main.links ∧ address.startsWith "https://" = true ∧
    ∃ event token before, msgs = .start (.gesture event token) :: before ∧
      Start.canPress event = true ∧ .start (.press (.link address)) ∈ before := by
  have ok := (run_ok s msgs).2.2 _ h
  have may := ok.1
  simp only [Main.mayOpen, Bool.and_eq_true, List.contains_iff_mem] at may
  exact ⟨may.1, may.2, ok.2⟩

/-- **LeanNES reads only files that somebody named.** If a run asks to read a file, then it is the game that
the program was started with, or a message of the run names it (`Names`): the system hands it over, it was
dropped on the window, or the user chose it in a file dialog. -/
theorem only_named_files (s : App.Settings) (msgs : List App.Msg) (grant : Files.Grant)
    (h : .app (.app (.files (.read grant))) ∈ (run s msgs).2) : Named s msgs grant.source :=
  (run_ok s msgs).2.2 _ h

/-! ## The claims are not empty -/

/-- A run that reads a file: the program is started with a game. -/
theorem game_is_read (path version : String) :
    .app (.app (.files (.read ⟨0, .given path⟩))) ∈ (run { version, game := some path } []).2 := by
  exact List.mem_singleton.mpr rfl

/-- A run that opens a link: the user presses the address in About. -/
theorem link_is_opened (version : String) (event : Event) (token : UserActivation)
    (press : Start.canPress event = true) (escape : Start.isEscape event = false) :
    .app (.openLink Start.projectAddress) ∈ (run { version }
      [.start (.gesture event token), .start (.press (.link Start.projectAddress))]).2 := by
  have may : Main.mayOpen Start.projectAddress = true := by decide +kernel
  -- A command that is not kept back is among the commands of its message.
  have given (msg : App.Msg) (m : Main.Model) (cmd : Command) (no : Main.answered cmd = false)
      (h : cmd ∈ (App.update msg m.app).2.filterMap (Main.translate (Main.gesture msg))) :
      cmd ∈ (Main.update msg m).2 := by
    unfold Main.update
    dsimp only
    generalize (m.waiting && !_) = wait
    split
    · exact List.mem_filter.mpr ⟨h, by simp [no]⟩
    split
    · exact List.mem_filter.mpr ⟨h, by simp [no]⟩
    · exact List.mem_append.mpr (.inr h)
  have outer (msg : App.Msg) (m : Main.Model) :
      (Main.update msg m).1.app.start = (App.update msg m.app).1.start := by
    unfold Main.update
    dsimp only
    generalize (m.waiting && !_) = wait
    split
    · rfl
    split <;> rfl
  have inner (part : Start.Msg) (m : App.Model) :
      (App.update (.start part) m).1.start = (App.toStart part m).1.start := by
    simp only [App.update, App.handle]
    split <;> rfl
  change _ ∈ (Main.update _ (Main.update _ (run { version } []).1).1).2
  generalize (run { version } []).1 = first
  have pending : (Main.update (.start (.press (.link Start.projectAddress))) first).1.app.start.pending =
      some (.link Start.projectAddress) := by
    rw [outer, inner]
    rfl
  generalize (Main.update (.start (.press (.link Start.projectAddress))) first).1 = m at pending
  refine given _ _ _ rfl (List.mem_filterMap.mpr ⟨.openURI token Start.projectAddress, ?_, ?_⟩)
  · have asked : (App.toStart (.gesture event token) m.app).2 = [.openURI token Start.projectAddress] := by
      simp [App.toStart, Start.update, escape, press, pending]
    simp only [App.update, App.handle]
    split <;> simp [asked]
  · simp [Main.translate, Main.gesture, press, may]

/-! ## Only the three standard axioms -/

/-- info: 'GUI.Spec.Requests.only_own_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_own_effects

/-- info: 'GUI.Spec.Requests.only_two_capabilities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_two_capabilities

/-- info: 'GUI.Spec.Requests.only_own_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_own_links

/-- info: 'GUI.Spec.Requests.only_named_files' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_named_files

/-- info: 'GUI.Spec.Requests.game_is_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms game_is_read

/-- info: 'GUI.Spec.Requests.link_is_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_is_opened

end GUI.Spec.Requests
