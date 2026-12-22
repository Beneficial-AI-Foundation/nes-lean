import LeanGtk.App.Program
import LeanGtk.View.Map
import LeanGtk.View.Theme
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.Text

/-!
# The start screen, About and Keys

What the window shows until a game runs (`start_screen` of `SRC/NATIVE/window.tcl`), and the two
sheets of the Help menu (`about` and `show_keys` there), with the same texts.

The module is a part for a larger program: a `State`, messages `Msg`, a pure `update` and views.
It never opens a file. A program that uses it

* keeps a `State` in its model and wraps `Msg` in one of its own messages;
* adds `subscriptions wrap` to its subscriptions;
* shows `screen n state` (mapped with `View.map wrap`) while no game is loaded;
* passes the whole window's view through `withSheet`, which adds the open sheet, over the start
  screen and over a game alike;
* opens a sheet with `Msg.show .about` or `Msg.show .keys`;
* acts on the `Event` that `update` returns: `openGame` means "show the file chooser".

## How a link gets its user gesture

lean-gtk runs `Cmd.openURI` only with a `UserActivation`, which its runtime issues for a real
press, release or key press and hands out only through an `.activated` subscription. The message
of a pressed control does not carry one. For one input event the runtime delivers the control's
message first and the `.activated` message right after it. So `Msg.press` only notes what was
asked for, and the `Msg.gesture` that follows does it, with the token of that same event. A
gesture that cannot press a control (such as the start of the next click) drops the note, so an
old request is not carried out by a later click.
-/

namespace GUI.Start

open LeanGtk

/-! ## The texts -/

/-- The title of the start screen. -/
def title : String := "LeanNES"

/-- The introduction: one entry for each of its two lines. -/
def introduction : List String :=
  ["A NES emulator written in Lean 4, with proofs about the console it emulates.",
   "No game is included: open a game file that you have the right to use."]

/-- The label of the button that asks for the file chooser. -/
def openLabel : String := "Open a Game File…"

/-- The line above the links. -/
def freeGamesLine : String := "Free games to download, with their source code:"

/-- The free games: the words of each link and its address. -/
def freeGames : List (String × String) :=
  [("nes15 by Mathew Brenaman (the Fifteen Puzzle, BSD-style licence)",
    "https://github.com/christopherpow/nes-test-roms/tree/95d8f621ae55cee0d09b91519a8989ae0e64753b/nes15-1.0.0"),
   ("Thwaite by Damian Yerrick (missile defence, GNU GPL)",
    "https://github.com/pinobatch/thwaite-nes/releases"),
   ("Concentration Room by Damian Yerrick (cards, GNU GPL)",
    "https://github.com/pinobatch/croom-nes/releases")]

/-- The line about the keys at the bottom of the start screen. -/
def keysLine : String :=
  "Keys: arrow keys = control pad, X = A, Z = B, Enter = Start, Tab = Select, P = pause, R = reset"

/-- The heading of About: the app's name and its version. -/
def aboutHeading (version : String) : String := s!"LeanNES {version}"

/-- The first paragraph of About. -/
def aboutText : String :=
  "A NES emulator written in Lean 4. Proofs about the console it emulates are checked by Lean; \
   the window, the keyboard and the sound around it are tested, not proved."

/-- The address of the project, a link in About. -/
def projectAddress : String := "https://github.com/Beneficial-AI-Foundation/nes-lean"

/-- What About says after the address. -/
def licenceText : String := "(MIT licence)"

/-- The last paragraph of About. -/
def trademarkText : String :=
  "NES is a trademark of Nintendo. LeanNES is not made, sponsored or endorsed by Nintendo. \
   No game is included."

/-- The heading of Keys. -/
def keysHeading : String := "Keys"

/-- The lines of Keys. -/
def keysText : List String :=
  ["Arrow keys: control pad", "X: A button", "Z: B button", "Enter: Start",
   "Tab or right Shift: Select", "P: pause or go on", "R: reset the console"]

/-- The label of the button that closes a sheet. -/
def closeLabel : String := "Close"

/-! ## State, messages, update -/

/-- The two sheets of the Help menu. -/
inductive Panel where
  | about | keys
  deriving DecidableEq, Repr

/-- Something a control asks for that needs the user's gesture. -/
inductive Request where
  /-- The button "Open a Game File…". -/
  | openGame
  /-- A link, with its address. -/
  | link (address : String)
  deriving DecidableEq, Repr

/-- The open sheet, and the request of the control pressed by the event being handled. -/
structure State where
  panel : Option Panel := none
  pending : Option Request := none
  deriving DecidableEq, Repr

/-- The messages of the start screen and the sheets. -/
inductive Msg where
  /-- A control was pressed. The gesture that pressed it follows as `gesture`. -/
  | press (request : Request)
  /-- A gesture of the user, from the `.activated` subscription. -/
  | gesture (event : LeanGtk.Event) (token : UserActivation)
  /-- Open a sheet; it takes the place of an open one. -/
  | «show» (panel : Panel)
  /-- Close the open sheet. -/
  | close

/-- What the surrounding program must do. -/
inductive Event where
  /-- Show the file chooser. The token is the gesture that asked for it. -/
  | openGame (token : UserActivation)
  deriving DecidableEq, Repr

/-- Whether an event is of the kind that presses a control: the release of the primary button,
or Enter or Space going down. -/
def canPress (event : LeanGtk.Event) : Bool :=
  !event.synthetic && match event.raw with
    | .pointer { action := .up 1, .. } => true
    | .key k => k.down && !k.repeat && (k.logical == .enter || k.logical == .space)
    | _ => false

/-- Whether an event is Escape going down. -/
def isEscape (event : LeanGtk.Event) : Bool :=
  !event.synthetic && match event.raw with
    | .key k => k.down && !k.repeat && k.logical == .escape
    | _ => false

/-- The new state, the commands to run (only ever `Cmd.openURI`), and what the surrounding
program must do. -/
def update {μ ε : Type} (msg : Msg) (s : State) : State × List (Cmd μ ε) × Option Event :=
  match msg with
  | .press request => ({ s with pending := some request }, [], none)
  | .show panel => ({ panel := some panel }, [], none)
  | .close => ({}, [], none)
  | .gesture event token =>
    if isEscape event then ({}, [], none) else
    let rest := { s with pending := none }
    if !canPress event then (rest, [], none) else
    match s.pending with
    | none => (rest, [], none)
    | some .openGame => (rest, [], some (.openGame token))
    | some (.link address) => (rest, [.openURI token address], none)

/-- The subscription `update` needs, for a program whose messages wrap `Msg` with `wrap`. -/
def subscriptions {μ : Type} (wrap : Msg → μ) : List (LeanGtk.Sub μ) :=
  [.activated fun event token => wrap (.gesture event token)]

/-! ## Views -/

/-- The size of the window at size `n`: 256·n by 240·n points. -/
def windowSize (n : Nat) : Size := ⟨.ofPx (256 * n), .ofPx (240 * n)⟩

/-- The height of the small text of the start screen at size `n`, in pixels. At size 1 it is as
large as the 240 rows allow. -/
def smallText (n : Nat) : Nat := if n ≤ 1 then 9 else if n == 2 then 12 else 5 * n

/-- The height of the title at size `n`, in pixels. -/
def bigText (n : Nat) : Nat := max 18 (12 * n)

/-- Set the text of a view, which must be of the given style, `pixels` high. This replaces the
desktop's text scale: the window has a fixed size, so its text must have one too. -/
def sized {μ : Type} (v : View μ) (pixels : Nat) (style : TypeStyle := .body) : View μ :=
  v.environment .textScale ((pixels : Rat) / (Typography.base style).toRat)

/-- Break a text into lines of at most `columns` characters, only where `separator` stands: a space,
or a comma and a space, whose comma then ends the line. A longer piece gets a line of its own. -/
def breakLines (columns : Nat) (text : String) (separator : String := " ") : List String :=
  let mark := separator.trimAscii.toString
  let step := fun ((done, line) : List String × String) (piece : String) =>
    let longer := line ++ separator ++ piece
    if longer.length + mark.length ≤ columns then (done, longer) else ((line ++ mark) :: done, piece)
  match text.splitOn separator with
  | [] => []
  | first :: rest =>
    let (done, last) := rest.foldl step ([], first)
    (last :: done).reverse

/-- The most characters in a line of the start screen at size `n`, so that it fits the window. -/
def screenColumns (n : Nat) : Nat := if n ≤ 1 then 50 else if n == 2 then 76 else 100

/-- A paragraph with every line centred. lean-gtk's `Text` starts all lines of a paragraph at the
left, so each line is a text of its own. -/
def centred {μ : Type} (n : Nat) (text : String) (separator : String := " ") : View μ :=
  VStack (spacing := 0) do
    for line in breakLines (screenColumns n) text separator do Text line

/-- A link that shows `lines`, in text `pixels` high, and is named `name` to accessibility tools.
lean-gtk's `Link` draws its underline at the lower edge of its box, which is far below a small
text and through the second line of a long one; here it is right below the last line. -/
def link (pixels : Nat) (name : String) (lines : List String) (address : String) : View Msg :=
  let underline (frame : IRect) (scale : Scale) (ink : Rgba) : DisplayList :=
    let inset := roundHalf (8 * scale.factor)
    -- A line of the bundled font is 1.21 times the text's height.
    let below := roundHalf ((lines.length * pixels : Nat) * (121 / 200 : Rat) * scale.factor)
    let y := (frame.y0 + frame.y1) / 2 + below
    let thickness := max 1 (roundHalf (scale.factor * pixels / 16))
    .roundedRect ⟨.ofPx (frame.x0 + inset), .ofPx (y - thickness), .ofPx (frame.x1 - inset), .ofPx y⟩
      0 (.solid ink)
  ((Link ("\n".intercalate lines) (Msg.press (.link address))).accessibilityLabel name).mapNodes
    fun node => { node with props := { node.props with draw := some underline } }

/-- The start screen for a window of size `n`: white, #cccccc, #8fc8ff and #999999 on black.
While it is `covered`, by a sheet or by something of the surrounding program, its links are plain
text: lean-gtk draws a disabled link as a box. -/
def screen (n : Nat) (s : State) (covered : Bool := s.panel.isSome) : View Msg :=
  let grey := Rgba.ofRgb 0xcc 0xcc 0xcc
  let gap : Len := .ofPx (if n ≤ 1 then 3 else 8 * n)
  let content : View Msg := VStack (spacing := gap) do
    sized ((Text title).font .title |>.foreground (Rgba.ofRgb 255 255 255)) (bigText n) .title
    (VStack (spacing := 0) do
      for line in introduction do centred n line) |>.foreground grey
    Button.standard openLabel (Msg.press .openGame)
    (VStack (spacing := 0) do
      (Text freeGamesLine).foreground grey
      for (words, address) in freeGames do
        let shown : View Msg := if covered
          then (centred n words).insets { top := 4, bottom := 4 } |>.frame (minHeight := 24)
          else link (smallText n) words (breakLines (screenColumns n) words) address
        shown.foreground (Rgba.ofRgb 0x8f 0xc8 0xff))
    (centred n keysLine ", ").foreground (Rgba.ofRgb 0x99 0x99 0x99)
  let size := windowSize n
  sized (content.frame (width := some size.w) (height := some size.h)) (smallText n)
    |>.background (Rgba.ofRgb 0 0 0) |>.theme .dark

/-- The height of a sheet's text at size `n`, in pixels. -/
def sheetText (n : Nat) : Nat := if n ≤ 1 then 9 else if n == 2 then 12 else 14

/-- The size of a sheet at size `n`. Its text fits without scrolling. -/
def sheetSize (n : Nat) : Panel → Size
  | .about => if n ≤ 1 then ⟨248, 196⟩ else if n == 2 then ⟨400, 210⟩ else ⟨460, 245⟩
  | .keys => if n ≤ 1 then ⟨170, 155⟩ else if n == 2 then ⟨240, 195⟩ else ⟨270, 225⟩

/-- A paragraph of a sheet at size `n`, broken into lines that fit its width. The breaks are in
the text because a stack of lean-gtk gives a text only the height it has without wrapping. -/
def paragraph {μ : Type} (n : Nat) (text : String) : View μ :=
  let columns := if n ≤ 1 then 50 else 60
  (Text ("\n".intercalate (breakLines columns text))).accessibilityLabel text

/-- What a sheet shows. Its colours follow the desktop's light or dark appearance. -/
def sheetContent (n : Nat) (version : String) (panel : Panel) : View Msg :=
  let pixels := sheetText n
  let heading (text : String) : View Msg :=
    sized ((Text text).font .headline) (pixels + pixels / 3) .headline
  -- At size 1 the project's address is too long for one line.
  let address := if n ≤ 1 then ["https://github.com/", (projectAddress.drop 19).toString]
    else [projectAddress]
  let content : View Msg := match panel with
    | .about => VStack (alignment := .leading) (spacing := .ofPx (pixels / 2)) do
        heading (aboutHeading version)
        paragraph n aboutText
        VStack (alignment := .leading) (spacing := 0) do
          link pixels projectAddress address projectAddress
          Text licenceText
        paragraph n trademarkText
        Button.standard closeLabel Msg.close
    | .keys => VStack (alignment := .leading) (spacing := .ofPx (pixels / 2)) do
        heading keysHeading
        VStack (alignment := .leading) (spacing := 2) do
          for line in keysText do Text line
        Button.standard closeLabel Msg.close
  sized (content.padding (.ofPx pixels)) pixels

/-- `base`, the view of the whole window, with the open sheet over it, if one is open. `window`
is the size of `base`, `n` the size chosen in the View menu, `version` the app's version. While a
sheet is open the controls of `base` do not react. -/
def withSheet {μ : Type} (wrap : Msg → μ) (s : State) (window : Size) (n : Nat) (version : String)
    (base : View μ) : View μ :=
  match s.panel with
  | none => base
  | some panel =>
    let key := match panel with | .about => "about" | .keys => "keys"
    Sheet window base key (sheetSize n panel) (View.map wrap (sheetContent n version panel))

end GUI.Start
