import GUI.Start
import GUITest.Kit
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.Start`: the start screen, About and Keys

A small program holds the part as the shell will, and runs on the headless runtime. Controls are
pressed with pointer and key events at the place where they are laid out, so the tests cover the
way a user's gesture reaches `Cmd.openURI`. No test opens a display or a link.
-/

namespace GUITest.Start

open LeanGtk GUI.Start

/-- The state of the test program: the part's state, and how often it asked for the chooser. -/
structure Model where
  start : State := {}
  opens : Nat := 0

/-- The version the tests show in About. -/
def version : String := "1.2.3"

/-- What the window of size `n` shows in state `s`. -/
def view (n : Nat) (s : State) : View Msg := withSheet id s (windowSize n) n version (screen n s)

/-- The start screen and its sheets alone, at size `n`, with `panel` open at the start. -/
def program (n : Nat) (panel : Option Panel := none) : Program Model Msg Empty Unit where
  init := ({ start := { panel } }, [])
  update := fun msg m =>
    let (start, cmds, event) := update msg m.start
    ({ start, opens := m.opens + if event.isSome then 1 else 0 }, cmds)
  scene := fun m => Window "LeanNES" (view n m.start)
  subscriptions := fun _ => GUI.Start.subscriptions id

/-- The test program running on the headless runtime. -/
abbrev Machine := Headless.Machine Model Msg Empty .default

/-- Start the test program in a window of size `n`. -/
def launch (n : Nat) (panel : Option Panel := none) : IO Machine := do
  let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
  let cfg : Runtime.Config Msg .default := {
    context := { fonts, constraints := .tight (windowSize n) }
    target := { w := 256 * n, h := 240 * n } }
  let m ← get "start" (Headless.start (program n panel) cfg)
  check "no runtime error at the start" (m.steps.all (·.output.errors.isEmpty))
  return m

/-- Send native events one after another. Returns the machine and the addresses that lean-gtk
let through to the desktop, in order. A refused command is a runtime error and fails the test. -/
def send (n : Nat) (m : Machine) (events : List RawEvent) : IO (Machine × List String) := do
  let mut now := m
  let mut opened := []
  for event in events do
    now ← get "event" (Headless.send (program n) now (.native event))
    for step in now.steps do
      if let some e := step.output.errors.head? then throw (IO.userError s!"runtime error: {e}")
      for record in step.output.records do
        if let .privileged _ (.openURI address) := record.request then
          opened := opened ++ [address]
  return (now, opened)

/-- A node and all nodes under it. -/
partial def nodes (t : LaidOut Msg .default) : List (LaidOut Msg .default) :=
  t :: t.children.toList.flatMap nodes

/-- Every node of the presented window. -/
def presented (m : Machine) : IO (List (LaidOut Msg .default)) := do
  let some root := m.state.host.route.root | throw (IO.userError "nothing is presented")
  return nodes root

/-- The words of a node: its name for accessibility tools, or else the text it shows. -/
def words (t : LaidOut Msg .default) : String :=
  t.source.props.accessibilityLabel.getD (t.source.props.text ++ t.source.props.label)

/-- The centre of the control with this label. -/
def centre (m : Machine) (label : String) : IO Point := do
  let some t := (← presented m).find? fun t => words t == label && t.source.kind == .button
    | throw (IO.userError s!"no control \"{label}\"")
  let r := t.visibleFrame
  return ⟨⟨(r.x0.units + r.x1.units) / 2⟩, ⟨(r.y0.units + r.y1.units) / 2⟩⟩

/-- A press and release of the primary button at `p`. -/
def click (p : Point) : List RawEvent :=
  [.pointer { action := .enter, position := p }, .pointer { action := .down 1, position := p },
   .pointer { action := .up 1, position := p }]

/-- A key pressed and released. -/
def tapKey (key : LogicalKey) : List RawEvent :=
  [.key { physical := 9, logical := key, down := true },
   .key { physical := 9, logical := key, down := false }]

/-- Each link of the start screen, clicked, hands its own address to the desktop, once. A press
released elsewhere opens nothing, and neither does the next click outside every control. -/
def links : Case where
  name := "start.links"
  run := do
    let mut m ← launch 1
    for (words, address) in freeGames do
      let (next, opened) ← send 1 m (click (← centre m words))
      check s!"a click on \"{words}\" opens {address}, found {opened}" (opened == [address])
      check "nothing is left pending" (next.state.model.start == {})
      m := next
    let some (words, _) := freeGames.head? | throw (IO.userError "no link")
    let p ← centre m words
    let corner : Point := ⟨1, 1⟩
    let (last, opened) ← send 1 m
      ([.pointer { action := .down 1, position := p }, .pointer { action := .move, position := corner },
        .pointer { action := .up 1, position := corner }] ++ click corner)
    check s!"a press released elsewhere opens nothing, found {opened}" opened.isEmpty
    check "no request for the file chooser" (last.state.model.opens == 0)

/-- With the keyboard: Tab reaches the button and then each link, and Enter and Space press them. -/
def keyboard : Case where
  name := "start.keyboard"
  run := do
    let m ← launch 1
    let (m, opened) ← send 1 m (tapKey .tab ++ tapKey .enter)
    check "Enter on the button asks for the file chooser" (m.state.model.opens == 1 && opened.isEmpty)
    let (_, opened) ← send 1 m
      (tapKey .tab ++ tapKey .enter ++ tapKey .tab ++ tapKey .space ++ tapKey .tab ++ tapKey .enter)
    check s!"the three links open in order, found {opened}" (opened == freeGames.map (·.2))

/-- The button gives the outgoing request, once per click, and opens no link. -/
def openGame : Case where
  name := "start.openGame"
  run := do
    let m ← launch 1
    let p ← centre m openLabel
    let (m, opened) ← send 1 m (click p)
    check "one request for the file chooser" (m.state.model.opens == 1 && opened.isEmpty)
    let (m, _) ← send 1 m (click p)
    check "a second click is a second request" (m.state.model.opens == 2)

/-- A request whose gesture never came (an accessibility tool pressed the link, which gives no
gesture) is dropped by the next click and not carried out by it. -/
def stale : Case where
  name := "start.staleRequest"
  run := do
    let m ← launch 1
    let m ← get "press without a gesture" (Headless.send (program 1) m
      (.retry [{ message := .press (.link projectAddress) }]))
    check "the request waits for a gesture"
      (m.state.model.start.pending == some (.link projectAddress))
    let (m, opened) ← send 1 m (click ⟨1, 1⟩)
    check s!"a click elsewhere opens nothing, found {opened}" opened.isEmpty
    check "the request is dropped" (m.state.model.start == {})

/-- The texts are those of the Tcl/Tk app. `include_str` puts `window.tcl` into the test program
when it is compiled, so the test does not depend on the folder it runs in. -/
def texts : Case where
  name := "start.texts"
  run := do
    -- Tcl's line continuation inside a string, and its escape for a new line.
    let tcl := ((include_str "../../NATIVE/window.tcl").replace "\\\n" "").replace "\\n" "\n"
    let start := [s!"-text \"{title}\"", "\n".intercalate introduction, s!"-text \"{openLabel}\"",
      s!"\"{freeGamesLine}\"", s!"\"{keysLine}\""]
    let games := freeGames.flatMap fun (words, address) => [s!"\"{words}\"", s!"\"{address}\""]
    let sheets := [s!"-message \"{aboutHeading "$::version"}\"",
      s!"\"{aboutText}\n\n{projectAddress} {licenceText}\n\n{trademarkText}\"",
      s!"-message \"{keysHeading}\"", s!"\"{"\n".intercalate keysText}\""]
    for text in start ++ games ++ sheets do
      check s!"window.tcl has {text}" ((tcl.splitOn text).length > 1)

/-- Whether `inner` lies in `outer`. -/
def inside (inner outer : Rect) : Bool :=
  decide (outer.x0 ≤ inner.x0 ∧ outer.y0 ≤ inner.y0 ∧ inner.x1 ≤ outer.x1 ∧ inner.y1 ≤ outer.y1)

/-- The place of a text or a control's label: where its lines are, not the control's box. -/
def textFrame (t : LaidOut Msg .default) : Option Rect :=
  t.paragraph.map fun p => .ofOriginSize t.textOrigin ⟨p.contentWidth, p.size.h⟩

/-- Lay out the window of size `n` with `panel` open, without drawing it, and check the start
screen's texts and labels, or with a panel the sheet's: joined by spaces they are `expected`;
each lies inside the window and inside every clip; none is cut off; no two overlap. -/
def checkLayout (n : Nat) (panel : Option Panel) (expected : List String) : IO Unit := do
  let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
  let measured ← get "measure" ((build (view n { panel }).one).toLayout fonts)
  let root := (← get "place" (measured.place (.tight (windowSize n)))).root
  let some part := if panel.isSome then root.children.back? else some root
    | throw (IO.userError "no sheet is laid out")
  let window : Rect := .ofOriginSize ⟨0, 0⟩ (windowSize n)
  let mut found := []
  for t in nodes part do
    let some r := textFrame t | continue
    let text := words t
    let bare (s : String) : List Char := s.toList.filter (!·.isWhitespace)
    check s!"size {n}: \"{text}\" is what is shown"
      (bare text == bare (t.source.props.text ++ t.source.props.label))
    check s!"size {n}: \"{text}\" is inside the window" (inside r window)
    check s!"size {n}: \"{text}\" is not cut off"
      (!t.box.overflow && inside r t.frame && (t.clip.map (inside r)).getD true)
    for (other, r') in found do
      check s!"size {n}: \"{text}\" and \"{other}\" do not overlap" (decide (r ∩ r').IsEmpty)
    found := found ++ [(text, r)]
  let all := " ".intercalate (found.map (·.1))
  check s!"size {n}: the texts are those expected, found: {all}" (all == " ".intercalate expected)

/-- At sizes 1 to 4 every text of the start screen is there, whole, inside the window, and apart
from the others. -/
def layout : Case where
  name := "start.layout"
  run := do
    for n in [1, 2, 3, 4] do
      checkLayout n none ([title] ++ introduction ++ [openLabel, freeGamesLine] ++
        freeGames.map (·.1) ++ [keysLine])

/-- Open a sheet with its message, as a menu will; close it with its button, open it again and
close it with Escape. While it is open, a click where the start screen's button is does nothing
to that button. -/
def opensAndCloses (panel : Panel) (heading : String) : IO Unit := do
  let shown (m : Machine) : IO Bool :=
    return (← presented m).any (·.source.props.text == heading)
  let «open» (m : Machine) : IO Machine := do
    let m ← get "show" (Headless.send (program 1) m (.retry [{ message := .show panel }]))
    check "the sheet is open" (m.state.model.start.panel == some panel && (← shown m))
    return m
  let m ← launch 1
  check "no sheet at the start" (!(← shown m))
  let behind ← centre m openLabel
  let m ← «open» m
  let (m, _) ← send 1 m (click behind)
  check "the start screen does not react behind the sheet"
    (m.state.model.opens == 0 && m.state.model.start.panel == some panel)
  let (m, _) ← send 1 m (click (← centre m closeLabel))
  check "the button closes the sheet" (m.state.model.start == {} && !(← shown m))
  let m ← «open» m
  let (m, _) ← send 1 m (tapKey .escape)
  check "Escape closes the sheet" (m.state.model.start == {} && !(← shown m))

/-- About opens, and closes with its button and with Escape. -/
def aboutOpens : Case where
  name := "about.opensAndCloses"
  run := opensAndCloses .about (aboutHeading version)

/-- Keys opens, and closes with its button and with Escape. -/
def keysOpens : Case where
  name := "keys.opensAndCloses"
  run := opensAndCloses .keys keysHeading

/-- The address in About is a link to itself; the sheet stays open. -/
def aboutLink : Case where
  name := "about.link"
  run := do
    let m ← launch 1 (some .about)
    let (m, opened) ← send 1 m (click (← centre m projectAddress))
    check s!"a click opens the project's address, found {opened}" (opened == [projectAddress])
    check "the sheet stays open" (m.state.model.start == { panel := some .about })

/-- At sizes 1 to 4 every text of About is there, whole, without scrolling. -/
def aboutLayout : Case where
  name := "about.layout"
  run := do
    for n in [1, 2, 3, 4] do
      checkLayout n (some .about)
        [aboutHeading version, aboutText, projectAddress, licenceText, trademarkText, closeLabel]

/-- At sizes 1 to 4 every text of Keys is there, whole, without scrolling. -/
def keysLayout : Case where
  name := "keys.layout"
  run := do
    for n in [1, 2, 3, 4] do
      checkLayout n (some .keys) ([keysHeading] ++ keysText ++ [closeLabel])

end GUITest.Start
