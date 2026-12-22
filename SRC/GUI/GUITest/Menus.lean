import GUI.Menus
import GUI.Pace
import GUITest.Kit
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Tree.BundledFonts

/-!
# Tests of `GUI.Menus`: the menus and their shortcuts

The entries are compared with those that `SRC/NATIVE/window.tcl` makes, read out of that file. A
small shell holds the menus as the real one will and runs on the headless runtime, where entries
are chosen with the pointer and shortcuts pressed as key events. No test opens a display.
-/

namespace GUITest.Menus

open LeanGtk GUI GUI.Menus

/-! ## Against window.tcl -/

/-- One menu entry of `window.tcl`. -/
structure Row where
  /-- The menu, by its Tk name: "apple", "file", "game", "view" or "help". -/
  menu : String
  /-- Its label. -/
  title : String
  /-- Its accelerator text, or "". -/
  hint : String
  /-- "command", "checkbutton" or "radiobutton". -/
  kind : String
  /-- A separator comes before it. -/
  separated : Bool
  /-- It is disabled when the window opens. -/
  disabled : Bool
  deriving DecidableEq, Repr

/-- What stands between `before` and the next `after` in a text, or "". -/
def between (text before after : String) : String :=
  match text.splitOn before with
  | _ :: rest :: _ => (rest.splitOn after).headD ""
  | _ => ""

/-- The entries `window.tcl` makes, in order, on the Mac or elsewhere. Read are its lines with
".menu.<name> add", with the two forms of `if` that stand around some of them. -/
def tclRows (mac : Bool) : List Row := Id.run do
  let mut rows := []
  let mut active := true
  let mut separated := false
  for line in (include_str "../../NATIVE/window.tcl").splitOn "\n" do
    let onMac := (line.splitOn "if {$system eq \"aqua\"} {").length > 1
    let offMac := (line.splitOn "if {$system ne \"aqua\"} {").length > 1
    let here := active && !(onMac && !mac) && !(offMac && mac)
    if (onMac || offMac) && line.endsWith "{" then active := here
    if line == "}" then active := true
    if !here then continue
    let menu := between line ".menu." " add "
    let kind := ((between line " add " "\n").splitOn " ").headD ""
    if menu.isEmpty || menu.contains ' ' || kind == "cascade" then continue
    if kind == "separator" then
      separated := true
      continue
    let title := between line "-label \"" "\""
    let hint := (between line "-accelerator \"" "\"").replace "$mod_text" (if mac then "Cmd" else "Ctrl")
    let numbers := if (title.splitOn "${n}").length > 1 then ["1", "2", "3", "4"] else [""]
    for n in numbers do
      rows := rows ++ [{ menu, title := title.replace "${n}" n, hint, kind, separated,
                         disabled := (line.splitOn "-state disabled").length > 1 }]
      separated := false
  return rows

/-- An entry of `GUI.Menus` in the same form, when no game is loaded. -/
def rowOf (e : Entry) : Row :=
  { menu := if e.menu == .app then "apple" else e.menu.key
    title := e.title, hint := (e.shortcut.map hint).getD ""
    kind := match e.mark with | .none => "command" | .check _ => "checkbutton" | .radio _ => "radiobutton"
    separated := e.separated, disabled := !e.action.enabled {} }

/-- Row 10: on Linux and on macOS the menus have the entries of `window.tcl`: the same menus,
titles, shortcuts, kinds, separators and order, and the same entries disabled at the start. -/
def reference : Case where
  name := "menus.reference"
  run := do
    for (backend, count) in [(Pad.Backend.x11, 11), (.wayland, 11), (.mac, 10)] do
      let wanted := tclRows (backend == .mac)
      check s!"window.tcl has {count} entries, found {wanted.length}" (wanted.length == count)
      let found := (entries backend {}).map rowOf
      check s!"the entries are {repr wanted}, found {repr found}" (found == wanted)
      let headings := ((table backend {} id).groups menuTitle).map (·.title)
      let expected := (if backend == .mac then ["LeanNES"] else []) ++ ["File", "Game", "View", "Help"]
      check s!"the headings are {expected}, found {headings}" (headings == expected)

/-- Row 10: Pause and Reset are enabled only with a game, all others always; the marks follow the
status; and lean-gtk's table, for a native menu bar, says the same. -/
def status : Case where
  name := "menus.status"
  run := do
    for loaded in [false, true] do
      for paused in [false, true] do
        for sound in [false, true] do
          for size in [1, 2, 3, 4] do
            let s : Status := { loaded, paused, sound, size }
            for backend in [Pad.Backend.x11, .mac] do
              let all := entries backend s
              let off := (all.filter fun e => !e.action.enabled s).map (·.title)
              check s!"disabled with {repr s}: {off}" (off == if loaded then [] else ["Pause", "Reset"])
              let marked := (all.filter (!·.mark.text.isEmpty)).map (·.title)
              let wanted := (if paused then ["Pause"] else []) ++ (if sound then ["Sound"] else []) ++
                [s!"Size {size}×"]
              check s!"marked with {repr s}: {marked}" (marked == wanted)
              let rows := (table backend s id).rows
              check "the table has the same entries"
                (rows.map (·.item.message) == all.map (·.action) &&
                  rows.map (·.item.enabled) == all.map (·.action.enabled s))
              let titles := rows.map (·.item.title)
              check s!"the table's titles carry the marks, found {titles}"
                (titles.contains s!"• Size {size}×" && titles.contains "✓ Pause" == paused &&
                  titles.contains "✓ Sound" == sound)

/-- No two entries share a shortcut, on any platform, with or without a game; keys of entries are
unique; and no shortcut is a key of the pad, by its character or by its place. -/
def conflicts : Case where
  name := "menus.conflicts"
  run := do
    let padKeys : List LogicalKey := [.up, .down, .left, .right, .enter, .tab, .shift,
      .character 'x', .character 'z']
    for backend in [Pad.Backend.x11, .wayland, .mac] do
      for loaded in [false, true] do
        let shortcuts := shortcuts backend { loaded }
        check s!"no conflicts, found {repr shortcuts.conflicts}" shortcuts.conflicts.isEmpty
        for b in shortcuts.bindings do
          check s!"{hint b.chord} is no key of the pad"
            (!padKeys.contains b.chord.normalized.key &&
              (Pad.button? backend { physical := 0, logical := b.chord.key, down := true }).isNone)
        for pressed in padKeys do
          let event : KeyEvent := { physical := 0, logical := pressed, down := true }
          check s!"{repr pressed} is free" (key backend { loaded } false {} event).isNone
      let keys := (entries backend {}).map (·.key)
      check "the entries' keys are unique" (keys.eraseDups == keys)

/-! ## In a small shell -/

/-- The state of the test shell. -/
structure Model where
  menus : State := {}
  status : Status := {}
  /-- A sheet or the file chooser is open. -/
  covered : Bool := false
  /-- The actions carried out, in order. -/
  actions : List Action := []
  /-- Clicks on the button in the picture. -/
  clicks : Nat := 0

/-- The messages of the test shell. -/
inductive Msg where
  | menus (msg : GUI.Menus.Msg)
  | key (event : KeyEvent)
  | click

/-- Carry out an action as far as the menus show it. -/
def act (s : Status) : Action → Status
  | .togglePause => { s with paused := !s.paused }
  | .toggleSound => { s with sound := !s.sound }
  | .size size => { s with size }
  | _ => s

/-- The size of the test shell's window: size 1 and the bar. -/
def window : Size := ⟨256, .ofPx (240 + barHeight .x11)⟩

/-- What the window shows: the menus around a black picture with one button in its middle. -/
def shown (m : Model) : View Msg :=
  view .x11 256 240 m.status m.menus Msg.menus
    (((Button "Under" Msg.click).frame (width := some 256) (height := some 240)).background
      (Rgba.ofRgb 0 0 0))

/-- The test shell on Linux, with `status` and `opened` at the start. -/
def program (initial : Model) : Program Model Msg Empty Unit where
  init := (initial, [])
  update := fun msg m =>
    let menus (msg : GUI.Menus.Msg) : Model :=
      let (menus, action) := GUI.Menus.update m.status msg m.menus
      { m with menus, status := action.elim m.status (act m.status)
               actions := m.actions ++ action.toList }
    match msg with
    | .menus msg => (menus msg, [])
    | .key event => ((key .x11 m.status m.covered m.menus event).elim m menus, [])
    | .click => ({ m with clicks := m.clicks + 1 }, [])
  scene := fun m => Window "LeanNES" (shown m)
  subscriptions := fun _ => [.rawKeys Msg.key]

/-- The test shell on the headless runtime. -/
abbrev Machine := Headless.Machine Model Msg Empty .default

/-- Start the test shell. -/
def launch (initial : Model) : IO Machine := do
  let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
  let cfg : Runtime.Config Msg .default := {
    context := { fonts, constraints := .tight window }
    target := { w := 256, h := 240 + barHeight .x11 }
    host := { interval := GUI.Pace.period, routing := { focusable := GUI.Menus.focusable } } }
  let m ← get "start" (Headless.start (program initial) cfg)
  check "no runtime error at the start" (m.steps.all (·.output.errors.isEmpty))
  return m

/-- Send native events one after another; a runtime error fails the test. -/
def send (m : Machine) (events : List RawEvent) : IO Machine := do
  let mut now := m
  for event in events do
    now ← get "event" (Headless.send (program {}) now (.native event))
    for step in now.steps do
      if let some e := step.output.errors.head? then throw (IO.userError s!"runtime error: {e}")
  return now

/-- A node and all nodes under it. -/
partial def nodes {μ : Type} (t : LaidOut μ .default) : List (LaidOut μ .default) :=
  t :: t.children.toList.flatMap nodes

/-- A click with the primary button at `p`. -/
def clickAt (p : Point) : List RawEvent :=
  [.pointer { action := .enter, position := p }, .pointer { action := .down 1, position := p },
   .pointer { action := .up 1, position := p }]

/-- Click on the button or grey entry with this name. -/
def click (m : Machine) (name : String) : IO Machine := do
  let some root := m.state.host.route.root | throw (IO.userError "nothing is presented")
  let some t := (nodes root).find? fun t =>
      t.source.props.accessibilityLabel.getD t.source.props.label == name &&
        (t.source.kind == .button || t.source.props.accessibilityRole == some .menuItem)
    | throw (IO.userError s!"no control \"{name}\"")
  let r := t.visibleFrame
  send m (clickAt ⟨⟨(r.x0.units + r.x1.units) / 2⟩, ⟨(r.y0.units + r.y1.units) / 2⟩⟩)

/-- A key pressed, repeated twice and released. -/
def hold (logical : LogicalKey) (modifiers : Modifiers := {}) : List RawEvent :=
  let event : KeyEvent := { physical := 200, logical, down := true, modifiers }
  [.key event, .key { event with «repeat» := true }, .key { event with «repeat» := true },
   .key { event with down := false }]

/-- Row 10: every entry, chosen with the pointer, gives its action once and closes its menu; the
grey ones give nothing. -/
def pointer : Case where
  name := "menus.pointer"
  run := do
    for loaded in [true, false] do
      let mut m ← launch { status := { loaded } }
      for e in entries .x11 { loaded } do
        if !loaded && e.menu != .game then continue
        let before := m.state.model.actions
        m ← click m e.menu.title
        check s!"{e.menu.title} is open" (m.state.model.menus.opened == some e.menu)
        m ← click m e.title
        let wanted := if e.action.enabled { loaded } then [e.action] else []
        let found := m.state.model.actions.drop before.length
        check s!"\"{e.title}\" gives {repr wanted}, found {repr found}" (found == wanted)
        check "the menu is closed" m.state.model.menus.opened.isNone

/-- Row 10: every shortcut gives its action once, however long the key is held, with Caps Lock and
where allowed with Shift. With another modifier, without a game (P, R), or while something
covers the picture, it gives nothing. -/
def keyboard : Case where
  name := "menus.keyboard"
  run := do
    let control : Modifiers := { control := true }
    let given (initial : Model) (key : LogicalKey) (modifiers : Modifiers) (wanted : List Action) :
        IO Unit := do
      let m ← send (← launch initial) (hold key modifiers)
      let found := m.state.model.actions
      check s!"{repr key} with {repr modifiers} gives {repr wanted}, found {repr found}"
        (found == wanted)
    let game : Model := { status := { loaded := true } }
    let all : List (LogicalKey × Modifiers × Action) :=
      [(.character 'o', control, .openGame), (.character 'q', control, .quit),
       (.character 'p', {}, .togglePause), (.character 'r', {}, .reset), (.function 1, {}, .about)]
    for (key, modifiers, action) in all do
      given game key modifiers [action]
      given { game with covered := true } key modifiers []
    for c in ['p', 'r'] do
      given {} (.character c) {} []
      given game (.character c.toUpper) { capsLock := true } [if c == 'p' then .togglePause else .reset]
      given game (.character c.toUpper) { shift := true } [if c == 'p' then .togglePause else .reset]
      for modifiers in [control, { alt := true }, { «meta» := true }] do
        given game (.character c) modifiers []
    given game (.character 'O') { control := true, shift := true } [.openGame]
    given game (.character 'Q') { control := true, shift := true } []
    given game (.character 'o') {} []
    -- On macOS the modifier is Cmd, and there is no Ctrl+O, Cmd+Q or F1.
    let onMac (logical : LogicalKey) (modifiers : Modifiers) : Option GUI.Menus.Msg :=
      key .mac { loaded := true } false {} { physical := 200, logical, down := true, modifiers }
    let command : Modifiers := { «meta» := true }
    check "Cmd+O opens a game" (onMac (.character 'o') command == some (.choose .openGame))
    check "P and R" (onMac (.character 'p') {} == some (.choose .togglePause) &&
      onMac (.character 'r') {} == some (.choose .reset))
    check "nothing else" ((onMac (.character 'o') control).isNone &&
      (onMac (.character 'q') command).isNone && (onMac (.function 1) {}).isNone)

/-- One menu at a time is open: another heading changes it; the same heading, Escape and a click
beside it close it, and that click reaches nothing else. Tab and Enter, which are Select and
Start, never open a menu or choose an entry. -/
def opened : Case where
  name := "menus.opened"
  run := do
    let isOpen (m : Machine) (menu : Option Menu) : IO Unit := do
      let found := m.state.model.menus.opened
      check s!"open is {repr menu}, found {repr found}" (found == menu)
    let m ← launch { status := { loaded := true } }
    let m ← send m (hold .tab ++ hold .enter ++ hold .tab ++ hold .enter)
    isOpen m none
    check "Tab reaches the picture's own button, not the menus" (m.state.model.clicks == 2)
    let m ← click m "File"
    isOpen m (some .file)
    let m ← click m "Game"
    isOpen m (some .game)
    let m ← click m "Game"
    isOpen m none
    let m ← send (← click m "View") (hold .escape)
    isOpen m none
    let m ← click m "Help"
    let m ← send m (clickAt ⟨20, 200⟩)
    isOpen m none
    let clicks := m.state.model.clicks
    let m ← click (← click m "File") "Under"
    isOpen m none
    check "a click beside the menu does not reach the button there" (m.state.model.clicks == clicks)
    let m ← click m "Under"
    check "the next click does" (m.state.model.clicks == clicks + 1)
    let m ← send (← click m "Game") (hold .tab ++ hold .enter ++ hold .space)
    isOpen m (some .game)
    check "no key of the pad chooses an entry" m.state.model.actions.isEmpty

/-- Whether `inner` lies in `outer`. -/
def inside (inner outer : Rect) : Bool :=
  decide (outer.x0 ≤ inner.x0 ∧ outer.y0 ≤ inner.y0 ∧ inner.x1 ≤ outer.x1 ∧ inner.y1 ≤ outer.y1)

/-- Row 10: with the bundled fonts the bar is `barHeight` high, its headings fit their widths, and
the bar and every open menu fit the window of size 1, with every text whole and apart from the
others. -/
def layout : Case where
  name := "menus.layout"
  run := do
    let fonts ← get "bundled fonts" (Driver.bundledFonts Driver.FontAsset.bytes)
    let natural (v : View GUI.Menus.Msg) : IO Size := do
      let t ← get "measure" ((build v.one).toLayout fonts (lim := .default))
      return (t.node.intrinsic t.layoutEnv).natural
    let status : Status := { loaded := true, paused := true }
    for (menu, group) in (menus .x11).zip ((table .x11 status GUI.Menus.Msg.choose).groups menuTitle) do
      let size ← natural
        (Start.sized (ViewM.emit (MenuBar.heading ⟨none, fun _ => .show none⟩ group)) textHeight)
      check s!"{menu.title} is {barHeight .x11} high, found {size.h}" (size.h == .ofPx (barHeight .x11))
      check s!"{menu.title} fits {headingWidth menu}, needs {size.w}"
        (decide (size.w ≤ .ofPx (headingWidth menu)))
    check "the bar fits a width of 256" (((menus .x11).map headingWidth).sum ≤ 256)
    check "no bar in the window on macOS" (barHeight .mac == 0)
    for loaded in [true, false] do
      for menu in menus .x11 do
        let status := { status with loaded }
        let rows := (entries .x11 status).filter (·.menu == menu)
        let size ← natural (menuView .x11 status menu)
        check s!"the menu {menu.title} is {menuWidth menu} by {menuHeight rows}, found {size.w} by {size.h}"
          (size == ⟨.ofPx (menuWidth menu), .ofPx (menuHeight rows)⟩)
        let model : Model := { status, menus := { opened := some menu } }
        let measured ← get "measure" ((build (shown model).one).toLayout fonts (lim := .default))
        let root := (← get "place" (measured.place (.tight window))).root
        check "the window is not too small" (!root.box.overflow)
        let some panel := root.children.back? | throw (IO.userError "no menu is laid out")
        let some list := panel.children[0]? | throw (IO.userError "the menu is empty")
        let frame := list.frame
        check s!"the menu {menu.title} has its full size below the bar"
          (inside frame ⟨0, .ofPx (barHeight .x11), window.w, window.h⟩ && list.box.size == size)
        for t in nodes list do
          if t.source.props.accessibilityRole == some .menuItem then
            check "an entry can be clicked over its whole width"
              (t.box.size == ⟨.ofPx (menuWidth menu - 2), .ofPx rowHeight⟩)
        let mut found := []
        for t in nodes list do
          let some p := t.paragraph | continue
          let text := t.source.props.text
          if text.isEmpty then continue
          let r : Rect := .ofOriginSize t.textOrigin ⟨p.contentWidth, p.size.h⟩
          check s!"\"{text}\" is whole and inside" (!t.box.overflow && inside r frame)
          for (other, r') in found do
            check s!"\"{text}\" and \"{other}\" do not overlap" (decide (r ∩ r').IsEmpty)
          found := found ++ [(text, r)]
        let wanted := rows.flatMap fun e =>
          [e.mark.text, e.title, (e.shortcut.map hint).getD ""].filter (!·.isEmpty)
        check s!"the texts are {wanted}, found {found.map (·.1)}" (found.map (·.1) == wanted)

end GUITest.Menus
