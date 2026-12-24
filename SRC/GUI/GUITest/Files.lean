import GUI.Files
import GUITest.Kit
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.Files`: opening a game file

Most tests run a small shell on the headless runtime: it embeds `GUI.Files` as the real one will,
and a pure fake effect handler answers from a made-up file system. Keys, clicks and drops go in as
the native events a display would send. No test opens a display or reads a file.
-/

namespace GUITest.Files

open LeanGtk GUI

/-! ## A small shell -/

/-- What the small shell keeps: the part under test, and about the game its title and how many
were loaded. The session itself is kept to see that a refused file leaves it. -/
private structure ShellModel where
  files : GUI.Files.State
  title : String := GUI.Files.noGameTitle
  game : Option Play.Session := none
  loads : Nat := 0

/-- The messages of the small shell. -/
private inductive ShellMsg where
  | files (msg : GUI.Files.Msg)
  | key (event : KeyEvent)

/-- Pass a message to `GUI.Files.update` and do what its outcome says. -/
private def toFiles (msg : GUI.Files.Msg) (m : ShellModel) :
    ShellModel × List (Cmd ShellMsg GUI.Files.Fx) :=
  let step := GUI.Files.update msg m.files
  let m := {m with files := step.state}
  let m := match step.outcome with
    | .none => m
    | .loaded session title => {m with game := some session, title, loads := m.loads + 1}
  (m, step.effects.map .app)

/-- The window of the tests: the smallest one. -/
private def window : Size := ⟨256, 240⟩

/-- The small shell. Ctrl+O opens the chooser, as the menu of the real one will. Under the chooser
is a text on a background, so that a drop has to work on a tree and not only on one node. -/
private def program (start : GUI.Files.State) :
    Program ShellModel ShellMsg GUI.Files.Fx GUI.Files.Reply where
  init := ({files := start}, [])
  update msg m := match msg with
    | .files msg => toFiles msg m
    | .key event =>
      if m.files.isOpen then
        match GUI.Files.key event m.files with
        | some msg => toFiles msg m
        | none => (m, [])
      else if event.down && event.modifiers.control && event.logical == .character 'o' then
        toFiles .open m
      else (m, [])
  scene m := Window m.title
    (GUI.Files.view window ((Text "The game").background .canvas) m.files .files)
  subscriptions _ := [.rawKeys .key]
  onEffect _ reply := some (.files (.reply reply))

/-- The small shell on the headless runtime. -/
private abbrev Running := Headless.Machine ShellModel ShellMsg GUI.Files.Fx .default

/-- Start the small shell with its chooser at /games. -/
private def start : IO Running := do
  let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
  let cfg : Runtime.Config ShellMsg .default := {
    context := { fonts, constraints := .tight window }
    target := { w := 256, h := 240 } }
  get "start" (Headless.start (program {folder := "/games"}) cfg)

/-- Send one input; an error the runtime reports fails the test. -/
private def send (m : Running) (input : HostInput ShellMsg GUI.Files.Reply) : IO Running := do
  let m ← get "input" (Headless.send (program {}) m input)
  for step in m.steps do
    for error in step.output.errors do
      throw (IO.userError s!"the runtime reports: {error}")
  return m

/-- Give the shell a message for `GUI.Files`, as a menu or a system event does. -/
private def tell (m : Running) (msg : GUI.Files.Msg) : IO Running :=
  send m (.retry [{message := .files msg}])

/-- Press and release a key. -/
private def press (m : Running) (logical : LogicalKey) (control : Bool := false) :
    IO Running := do
  let event : KeyEvent := {physical := 1, logical, down := true, modifiers := {control}}
  let m' ← send m (.native (.key event))
  let released ← send m' (.native (.key {event with down := false}))
  return {released with steps := m'.steps ++ released.steps}

/-- The effects asked for by the last input. -/
private def effects (m : Running) : List (EffectId × GUI.Files.Fx) :=
  (m.steps.map (·.output.effects)).toList.flatMap Array.toList

/-- What the control with this name looks like to a screen reader, if it is shown. -/
private def control (m : Running) (name : String) : Option A11y.Entry := do
  let tree ← m.state.accessibility
  tree.entries.find? fun e => e.name == name && e.actions.contains .focus

/-- Press Tab until the control with this name has the focus, then Enter. -/
private def activate (m : Running) (name : String) : IO Running := do
  let mut m := m
  for _ in [:20] do
    if (control m name).any (·.focused) then return ← press m .enter
    m ← press m .tab
  throw (IO.userError s!"Tab does not reach the control {name}")

/-! ## A made-up file system -/

/-- The 16-byte header and the two empty banks of a game with nothing in it, as in
`GUITest/Emulator.lean`. -/
private def blankGame : ByteArray :=
  ByteArray.mk #[0x4E, 0x45, 0x53, 0x1A, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ++ ByteArray.mk (Array.replicate (16384 + 8192) 0)

/-- A file that is no game. -/
private def text : ByteArray := "This is not a game.".toUTF8

/-- The folders of the made-up file system. -/
private def folder : String → Option (Array FileChooser.Entry)
  | "/" => some #[⟨"games", .directory⟩]
  | "/games" => some #[⟨"readme.txt", .file⟩, ⟨"b.nes", .file⟩, ⟨"More", .directory⟩]
  | "/games/More" => some #[⟨"Deep.NES", .file⟩]
  | _ => none

/-- The files of the made-up file system. -/
private def file (path : String) : Except String ByteArray :=
  if ["/games/b.nes", "/games/More/Deep.NES", "/tmp/a b.nes"].contains path then .ok blankGame
  else if ["/games/readme.txt", "/tmp/bad.nes"].contains path then .ok text
  else .error "no such file"

/-- The fake effect handler: the answer to one effect. -/
private def answer : GUI.Files.Fx → GUI.Files.Reply
  | .list ticket => .listed ticket (folder ticket.directory)
  | .ask number _ | .look number => .asked number .unavailable
  | .read grant => .read grant (file grant.source.path)

/-- Answer the effects of the last input, and those that follow from the answers. -/
private def serve (m : Running) : IO Running := do
  let mut m := m
  for _ in [:10] do
    let waiting := effects m
    if waiting.isEmpty then return m
    for (id, fx) in waiting do m ← send m (.effectDone id (answer fx))
  throw (IO.userError "the effects do not end")

/-- The names the open chooser shows; `none` if it is closed or has no listing. -/
private def names (s : GUI.Files.State) : Option (List String) :=
  match s.panel with
  | .choosing chooser => match chooser.listing with
    | .ready entries => some (entries.toList.map (·.name))
    | _ => none
  | _ => none

/-- The explanation in the box, if it is open. -/
private def boxText (s : GUI.Files.State) : Option String :=
  match s.panel with
  | .refused explanation => some explanation
  | _ => none

/-- Check the title, the number of games loaded and that nothing is open. -/
private def checkPlaying (m : Running) (title : String) (loads : Nat) : IO Unit := do
  let model := m.state.model
  check s!"the window's title {title}, found {m.state.title}" (m.state.title == title)
  check s!"{loads} game(s) loaded, found {model.loads}" (model.loads == loads)
  check "a session as soon as a game was loaded" (model.game.isSome == decide (0 < loads))
  check "neither the chooser nor the box is open" (!model.files.isOpen)
  check "nothing is being read" model.files.reading.isNone

/-! ## The tests -/

/-- Row 9: the title is "LeanNES – " and the file name without folder and last extension, without
characters that cannot be shown or that turn the text around, and not over 60 characters. -/
def title : Case where
  name := "files.title"
  run := do
    let long := "".pushn 'a' 60
    let cases := [
      ("/games/nes15.nes", "LeanNES – nes15"),
      ("nes15.nes", "LeanNES – nes15"),
      ("/a.b/My Game v1.2.NES", "LeanNES – My Game v1.2"),
      ("/a.b/game", "LeanNES – game"),
      ("/games/Żółw 亀.nes", "LeanNES – Żółw 亀"),
      ("/games/a\nb\x1b[1m\x7f\u0085.nes", "LeanNES – ab[1m"),
      ("/games/evil\u202Esen.exe\u2066\u200F\u061C.nes", "LeanNES – evilsen.exe"),
      ("/games/\u202E\u200B .nes", "LeanNES"),
      ("/games/.nes", "LeanNES"),
      ("/games/", "LeanNES"),
      ("", "LeanNES"),
      ("/" ++ long ++ ".nes", "LeanNES – " ++ long),
      ("/" ++ long ++ "b.nes", "LeanNES – " ++ "".pushn 'a' 59 ++ "…")]
    for (path, wanted) in cases do
      let found := GUI.Files.title path
      check s!"the title {wanted} for {path.quote}, found {found.quote}" (found == wanted)
    let box := GUI.Files.explanation "/x/a\u202E\n.nes" "bad\u2067\r\n thing"
    check s!"no such character in the box either, found {box.quote}" (box == "a.nes: bad thing")

/-- Long texts for the box are broken at spaces, inside a word only if it is longer than a line,
and lose nothing but the spaces at the breaks. A long folder name keeps its end. -/
def breaking : Case where
  name := "files.breaking"
  run := do
    check "a short text stays as it is" (GUI.Files.breakLines 200 "a b" == "a b")
    -- Six letters of 9 and a space of 6.
    let found := GUI.Files.breakLines 60 "aaa bbb ccc"
    check s!"a break at a space, found {found.quote}" (found == "aaa bbb\nccc")
    let found := GUI.Files.breakLines 30 "aaaaaaa b"
    check s!"breaks in a long word, found {found.quote}" (found == "aaa\naaa\na b")
    check "a folder that fits" (GUI.Files.shortFolder 200 "/games" == "/games")
    let found := GUI.Files.shortFolder 75 "/home/someone/games"
    check s!"the end of a longer one, found {found}" (found == "…games")

/-- Row 7: which entries of a folder the chooser shows, and in what order; and the way up from the
first folder. -/
def listing : Case where
  name := "files.listing"
  run := do
    let entries : Array FileChooser.Entry := #[
      ⟨"b.nes", .file⟩, ⟨"C.NES", .file⟩, ⟨"a.Nes", .file⟩, ⟨"notes.txt", .file⟩, ⟨"nes", .file⟩,
      ⟨"zoo", .directory⟩, ⟨"Attic", .directory⟩, ⟨".config", .directory⟩, ⟨".x.nes", .file⟩,
      ⟨"b.nes", .file⟩, ⟨"..", .directory⟩, ⟨"a/b.nes", .file⟩, ⟨"x\ny.nes", .file⟩]
    let shown := fun all => (GUI.Files.visible all entries).toList.map (·.name)
    check s!"folders and games, found {shown false}"
      (shown false == ["Attic", "zoo", "a.Nes", "b.nes", "C.NES"])
    check s!"every file with a usable name, found {shown true}"
      (shown true ==
        [".config", "Attic", "zoo", ".x.nes", "a.Nes", "b.nes", "C.NES", "nes", "notes.txt"])
    let many := (Array.range 2000).map fun n => FileChooser.Entry.mk s!"{n}.nes" .file
    check "at most 500 entries" ((GUI.Files.visible false many).size == 500)
    let folders := [("/", []), ("/a", [1]), ("/home/me/x", [8, 5, 1]), ("C:/Games", [3]), ("", [])]
    for (path, wanted) in folders do
      let found := GUI.Files.parents path
      check s!"the folders above {path} have lengths {wanted}, found {found}" (found == wanted)

/-- Row 7, with the keyboard alone: Ctrl+O lists the folder, Tab and Enter pick the file and
press "Open", the file is read, and the game and its title are there. -/
def keyboard : Case where
  name := "files.keyboard"
  run := do
    let m ← start
    checkPlaying m "LeanNES" 0
    let m ← press m (.character 'o') (control := true)
    let [(_, .list ticket)] := effects m | check "one folder to list" false
    check s!"the folder /games, found {ticket.directory}" (ticket.directory == "/games")
    let m ← serve m
    check "the folder and the game are shown, the text is not"
      (names m.state.model.files == some ["More", "b.nes"])
    check "\"Open\" is off before a file is picked" ((control m "Open").all (·.disabled))
    let m ← activate m "b.nes"
    check "picking a file asks for nothing" (effects m).isEmpty
    let m ← activate m "Open"
    let [(_, .read grant)] := effects m | check "one file to read" false
    check s!"the file /games/b.nes, found {grant.source.path}"
      (grant.source.path == "/games/b.nes")
    check "the chooser is closed while the file is read" (!m.state.model.files.isOpen)
    check "no game before the reply" (m.state.model.loads == 0)
    let m ← serve m
    checkPlaying m "LeanNES – b" 1

/-- Row 7: into a folder and up again, up above the folder the chooser started in, all files and
back; the next chooser starts where the last file was chosen. -/
def browse : Case where
  name := "files.browse"
  run := do
    let shown := fun (m : Running) (wanted : List String) =>
      check s!"the chooser shows {wanted}, found {names m.state.model.files}"
        (names m.state.model.files == some wanted)
    let m ← serve (← tell (← start) .open)
    let m ← serve (← activate m "Up")
    shown m ["games"]
    let m ← serve (← activate m "Folder games")
    let m ← serve (← activate m "Show all files")
    shown m ["More", "b.nes", "readme.txt"]
    let m ← serve (← activate m "Show only .nes files")
    shown m ["More", "b.nes"]
    let m ← serve (← activate m "Folder More")
    shown m ["Deep.NES"]
    let m ← activate m "Deep.NES"
    let m ← serve (← activate m "Open")
    checkPlaying m "LeanNES – Deep" 1
    let m ← tell m .open
    let [(_, .list ticket)] := effects m | check "one folder to list" false
    check s!"the folder of the last file, found {ticket.directory}"
      (ticket.directory == "/games/More")

/-- Row 7: Escape and the button "Cancel" close the chooser, read nothing and leave the game. -/
def cancel : Case where
  name := "files.cancel"
  run := do
    let m ← serve (← tell (← start) (.load (.given "/games/b.nes")))
    checkPlaying m "LeanNES – b" 1
    for close in [fun m => press m .escape, fun m => activate m "Cancel"] do
      let m ← serve (← tell m .open)
      check "the chooser is open" m.state.model.files.isOpen
      let m ← close m
      check "nothing to do for the handler" (effects m).isEmpty
      checkPlaying m "LeanNES – b" 1

/-- Row 7: a reply that nobody waits for any more changes nothing: a listing of the folder
before, of an earlier chooser or with the chooser closed; a file asked for before the latest
one, or read twice. -/
def stale : Case where
  name := "files.stale"
  run := do
    let run := fun s msg => GUI.Files.update msg s
    let one := run {folder := "/games"} .open
    let [.list first] := one.effects | check "one folder to list" false
    let s := (run one.state (.reply (answer (.list first)))).state
    let deeper := run s (.choose (.user first (.select "More")))
    let [.list second] := deeper.effects | check "a second folder to list" false
    check "another ticket for another folder" (first != second)
    let late := run deeper.state (.reply (.listed first (folder "/games")))
    check "a listing of the folder before is ignored"
      ((names late.state).isNone && late.state.isOpen && late.effects.isEmpty)
    let good := run late.state (.reply (.listed second (folder "/games/More")))
    check "the listing asked for is taken" (names good.state == some ["Deep.NES"])
    let closed := (run good.state .close).state
    let late := run closed (.reply (.listed second (folder "/games/More")))
    check "a listing after closing is ignored" (!late.state.isOpen)
    let again := run closed .open
    let late := run again.state (.reply (.listed first (folder "/games")))
    check "a listing for an earlier chooser is ignored" (names late.state).isNone
    -- Two files asked for, one after the other.
    let one := run {} (.load (.given "/games/b.nes"))
    let [.read old] := one.effects | check "a file to read" false
    let two := run one.state (.load (.given "/games/b.nes"))
    let [.read new] := two.effects | check "a second file to read" false
    let isLoaded := fun (step : GUI.Files.Step) => match step.outcome with
      | .loaded .. => true
      | .none => false
    let late := run two.state (.reply (.read old (.ok blankGame)))
    check "the file asked for first is ignored" (!isLoaded late)
    let bad := run late.state (.reply (.read old (.error "no")))
    check "so is its error" (!bad.state.isOpen)
    let good := run bad.state (.reply (.read new (.ok blankGame)))
    check "the file asked for last is loaded" (isLoaded good)
    let twice := run good.state (.reply (.read new (.ok blankGame)))
    check "its reply counts once" (!isLoaded twice)
    let opened := run two.state .open
    let late := run opened.state (.reply (.read new (.ok blankGame)))
    check "a file still being read when the chooser opens is ignored"
      (!isLoaded late && late.state.isOpen)

/-- Row 7: a path from the command line or the system is read and loaded without the chooser, and
closes one that is open. -/
def given : Case where
  name := "files.given"
  run := do
    let m ← serve (← tell (← start) .open)
    let m ← tell m (.load (.given "/games/More/Deep.NES"))
    check "the chooser is closed" (!m.state.model.files.isOpen)
    checkPlaying (← serve m) "LeanNES – Deep" 1

/-- Drop a list of file addresses at a point of the window, as the X11 driver does after the drop
is complete. `none` if lean-gtk refuses the list or the point accepts no files. -/
private def drop (m : Running) (addresses : String) (place : Point) : IO (Option Running) := do
  let .ok payload := FileDrop.decode .default addresses.toUTF8 | return none
  let s := m.state
  let some targets := Route.fileTargets (Host.routing s.cfg.host s.subscriptions) s.host.route
    | return none
  let some target := FileDrop.targetAt targets.tree targets.accepts place | return none
  let some msg := targets.deliver ⟨target, place, payload⟩ | return none
  return some (← send m (.retry [{message := msg}]))

/-- Row 7: a file dropped on the window is loaded, wherever it lands and with the chooser open;
of several the first is; a list with anything but local files does not arrive. -/
def dropped : Case where
  name := "files.dropped"
  run := do
    let m ← start
    let center : Point := ⟨128, 120⟩
    let some once ← drop m "file:///tmp/a%20b.nes\r\n" center
      | check "the middle of the window accepts a file" false
    checkPlaying (← serve once) "LeanNES – a b" 1
    let some several ← drop m "file:///games/b.nes\r\nfile:///tmp/a%20b.nes\r\n" ⟨3, 236⟩
      | check "a corner of the window accepts files" false
    check "one file is read" ((effects several).length == 1)
    checkPlaying (← serve several) "LeanNES – b" 1
    let chooser ← serve (← tell m .open)
    let some over ← drop chooser "file:///games/b.nes\r\n" center
      | check "the open chooser accepts a file" false
    checkPlaying (← serve over) "LeanNES – b" 1
    for addresses in ["https://example.invalid/b.nes\r\n", "file://server/b.nes\r\n",
        "file:///games/b.nes\r\nhttps://example.invalid/b.nes\r\n", ""] do
      check s!"{addresses.quote} does not arrive" (← drop m addresses center).isNone
    let none := GUI.Files.update (.dropped #[]) {}
    check "an empty list does nothing" (none.effects.isEmpty && !none.state.isOpen)

/-- Row 8: a file that is no game, and one that cannot be read, open the box with the reason of
`Play.load` or of the handler; the running game and the title stay; Escape and a click on "OK"
close the box. -/
def refused : Case where
  name := "files.refused"
  run := do
    let reason ← match Play.load text with
      | .error reason => pure reason
      | .ok _ => throw (IO.userError "the text loads as a game")
    let m ← serve (← tell (← start) (.load (.given "/games/b.nes")))
    let refusedBox := fun (m : Running) (wanted : String) => do
      let model := m.state.model
      check s!"the box says {wanted}, found {boxText model.files}"
        (boxText model.files == some wanted)
      check "the running game stays" (model.loads == 1 && model.game.isSome)
      check s!"the title stays, found {m.state.title}" (m.state.title == "LeanNES – b")
    let bad ← serve (← tell m (.load (.given "/tmp/bad.nes")))
    refusedBox bad s!"bad.nes: {reason}"
    let shown := fun (m : Running) => (m.state.accessibility.map (·.entries)).getD []
    let onScreen := fun (wanted : String) => (shown bad).any fun e =>
      String.ofList (e.name.toList.map fun c => if c == '\n' then ' ' else c) == wanted
    check "the window shows \"This file cannot be played.\""
      (onScreen "This file cannot be played.")
    check "the window shows the file name and the reason" (onScreen s!"bad.nes: {reason}")
    checkPlaying (← press bad .escape) "LeanNES – b" 1
    let missing ← serve (← tell m (.load (.given "/tmp/none.nes")))
    refusedBox missing "none.nes: no such file"
    -- The button counts a click only after the pointer has rested on it for half a second.
    let some ok := (shown missing).find? fun e => e.name == "OK" | check "a button \"OK\"" false
    let place : Point := ⟨ok.bounds.x0 + 5, ok.bounds.y0 + 5⟩
    let pointer := fun action => HostInput.native (.pointer {action, position := place})
    let mut m := missing
    for input in [.clock 1000000, pointer .enter, .clock 700000000, pointer .move,
        pointer (.down 1), pointer (.up 1)] do
      m ← send m input
    checkPlaying m "LeanNES – b" 1

/-- Row 8: 16 MiB is passed on to `Play.load`, here a game with zeros after it; one byte more is
refused, though `Play.load` would take it; and the box says why. -/
def limit : Case where
  name := "files.limit"
  run := do
    check "the limit is 16 MiB" (GUI.Files.maxBytes == 16777216)
    let mut bytes := blankGame
    while bytes.size < GUI.Files.maxBytes do bytes := bytes ++ bytes
    let full := bytes.extract 0 GUI.Files.maxBytes
    let asked := GUI.Files.update (.load (.given "/x/big.nes")) {}
    let some grant := asked.state.reading | check "a file to read" false
    let after := fun result => GUI.Files.update (.reply (.read grant result)) asked.state
    match (after (.ok full)).outcome with
    | .loaded _ title => check "the title of the game" (title == "LeanNES – big")
    | .none => check "a game of exactly 16 MiB is loaded" false
    let over := full.push 0
    check "`Play.load` itself takes one byte more" (Play.load over).isOk
    let step := after (.ok over)
    check "one byte more gives no game" (step.outcome matches .none)
    check s!"the box says that it is too large, found {boxText step.state}"
      (boxText step.state == some "big.nes: the file is too large for a NES game")

end GUITest.Files
