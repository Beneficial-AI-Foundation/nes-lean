import GUI.Files
import GUI.Pace
import GUI.Pad
import GUI.Start
import LeanGtk.App.Program
import LeanGtk.Widgets.PixelView

/-!
# The shell: the window with a game in it (GUI_PLAN.md D-c, D-e, section 4 rows 1, 3 and 5)

One pure lean-gtk program: the model, its messages, `update`, the scene and the subscriptions.
The reference is the Tcl/Tk app: `tick`, `nes_load`, `nes_pause`, `nes_reset`, `nes_sound` and
`nes_size` of `SRC/NATIVE/window.c`, and the key bindings, `toggle_pause` and `set_size` of
`window.tcl`. As there, a reset does not drop the sound that is waiting: it presses the
console's reset button before the next frame, and the game's sound goes on from there.

## One frame of the app is one frame of the emulator

`frame` is the whole path of a frame message, and `Game.advance` the part of it that runs the
game: `Pace.Clock.advance` says how many frames are due, and `Pace.run` applies `Play.frame` that
often. The rest of `update` never touches the session, except `start`, which replaces it.

## One owner

`Play.frame` updates the console in place only while nothing else refers to the session. The model
holds the one reference. So the session comes in through `start`, a function and not a message;
the picture on the screen is a copy made once for each message that ran a frame; and the scene
and the subscriptions hold parts of the model that are not the session. The test
`shell.ownership` runs the compiled code.

## What the rest of the window puts in

* `start session title` begins a game: the shell's answer to `Files.Outcome.loaded`.
* `Places` has a place for the start screen, for a panel over the window, and for a menu bar.
* `Model.loaded`, `Model.paused`, `Model.sound` and `Model.size` are what the menus show, and
  `Msg.pause`, `Msg.reset`, `Msg.sound` and `Msg.size` what they send.
* While a panel has the keyboard, the program must not pass key events on to `Msg.key`, and must
  release the pad (`Pad.State.releaseAll`) when the panel opens.
-/

namespace GUI.Shell

open LeanGtk

/-! ## Sizes -/

/-- The picture's width in pixels of the console. -/
def width : Nat := 256

/-- The picture's height in pixels of the console. -/
def height : Nat := 240

/-- The sizes of the View menu: how many screen pixels wide and high a pixel of the console is. -/
def sizes : List Nat := [1, 2, 3, 4]

/-- The size the window starts with on a screen `screenHeight` pixels high: the largest that fits,
at most 3 and at least 1. 140 pixels are left for the title bar, the menus and the desktop's
own bars. -/
def startingSize (screenHeight : Nat) : Nat := max 1 (min 3 ((screenHeight - 140) / 240))

/-- The size shown when `chosen` is the size of the View menu: at least 2 while the file chooser
is open, which has no room for its list at size 1. -/
def shownSize (chosen : Nat) (chooserOpen : Bool) : Nat :=
  if chooserOpen then max 2 chosen else chosen

/-- The size of the window's inside at size `n`, with a menu bar `bar` high above the picture. -/
def windowSize (n : Nat) (bar : Nat := 0) : Size := ⟨.ofPx (width * n), .ofPx (height * n + bar)⟩

/-- A window that opens with this size and that the user cannot resize. -/
def fixedSize (size : Size) : WindowOptions :=
  { initial := some size, minimum := some size, maximum := some size }

/-! ## The model -/

/-- A game in the window. -/
structure Game where
  /-- The console. This is the only reference to it. -/
  session : Play.Session
  /-- A copy of the session's picture, ready to draw. It is made again only when a frame ran. -/
  picture : Option PixelStore
  /-- The window's title. -/
  title : String
  /-- The game stands still. -/
  paused : Bool := false
  /-- Press the console's reset button before the next frame. -/
  reset : Bool := false
  /-- When the next frame is due. -/
  clock : Pace.Clock := {}

/-- The state of the window. -/
structure Model where
  /-- The game, once one is loaded. -/
  game : Option Game := none
  /-- The keyboard as controller 1. -/
  pad : Pad.State := {}
  /-- Game > Sound. It says what the user wants, not whether there is a sound device. -/
  sound : Bool := true
  /-- The size chosen in the View menu, one of `sizes`. -/
  size : Nat := 3
  /-- The window system, which numbers the keys in its own way. -/
  backend : Pad.Backend := .x11

/-- The window without a game, on a screen `screenHeight` pixels high. -/
def Model.initial (backend : Pad.Backend) (screenHeight : Nat) : Model :=
  { backend, size := startingSize screenHeight }

/-- Whether a game is loaded: Pause and Reset can be used. -/
def Model.loaded (m : Model) : Bool := m.game.isSome

/-- Whether the game is paused; without a game it is not. -/
def Model.paused (m : Model) : Bool := m.game.any (·.paused)

/-- The window's title. -/
def Model.title (m : Model) : String := (m.game.map (·.title)).getD Files.noGameTitle

/-! ## Messages and effects -/

/-- What the shell reacts to. No message holds a session. -/
inductive Msg where
  /-- The display is ready for a new picture. -/
  | frame (info : FrameInfo)
  /-- A key went down or up. -/
  | key (event : KeyEvent)
  /-- Something happened to the window. -/
  | window (event : WindowEvent)
  /-- Pause the game or go on. Nothing without a game. -/
  | pause (on : Bool)
  /-- Press the console's reset button. Nothing without a game. -/
  | reset
  /-- Turn the sound on or off. -/
  | sound (on : Bool)
  /-- Choose a size of `sizes`; another number changes nothing. -/
  | size (n : Nat)

/-- What the shell asks of the outside. Without a sound device the handler does nothing. -/
inductive Fx where
  /-- Queue these samples: 44.1 kHz, 16-bit little-endian, mono. -/
  | pcm (samples : ByteArray)
  /-- Drop the sound that is queued and not yet played. -/
  | soundClear
  deriving DecidableEq

/-! ## The path of a frame -/

/-- The picture of a session, copied out of it. -/
def pictureOf (session : Play.Session) : Option PixelStore :=
  (PixelStore.decode (.rgb24 session.rgb width height)).toOption

/-- The keys of the next `Play.frame`: the pad's buttons, and bit 9 if the reset button is to be
pressed, which is then done. -/
def poll (now : Instant) : Pad.State × Bool → UInt32 × (Pad.State × Bool)
  | (pad, reset) =>
    let (buttons, pad) := pad.poll now
    (if reset then buttons ||| 0x200 else buttons, (pad, false))

/-- Run the frames that are due at time `now`, at most `Pace.cap`. Returns the game, the pad, and
the sound of these frames. -/
def Game.advance (now : Instant) (pad : Pad.State) (game : Game) : Game × Pad.State × ByteArray :=
  let ⟨session, picture, title, paused, reset, clock⟩ := game
  let (clock, due) := clock.advance now
  let ⟨session, (pad, reset), sound⟩ := Pace.run (poll now) due (pad, reset) session
  let picture := if due == 0 then picture else pictureOf session
  (⟨session, picture, title, paused, reset, clock⟩, pad, sound)

/-- A frame message at time `now`. While the game is paused, or without one, only the pad looks at
the clock. -/
def frame (now : Instant) (m : Model) : Model × List Fx :=
  let ⟨game, pad, sound, size, backend⟩ := m
  let pad := pad.settle now
  match game with
  | none => (⟨none, pad, sound, size, backend⟩, [])
  | some game =>
    if game.paused then (⟨some game, pad, sound, size, backend⟩, []) else
    let (game, pad, samples) := game.advance now pad
    (⟨some game, pad, sound, size, backend⟩,
      if sound && !samples.isEmpty then [.pcm samples] else [])

/-! ## Everything else -/

/-- Begin a game, in place of the one before: not paused, no reset waiting, no tap from before,
and no sound of the old game. A button that is held stays held. The session must be the
caller's only reference to it. -/
def start (session : Play.Session) (title : String) (m : Model) : Model × List Fx :=
  let picture := pictureOf session
  ({ m with
      game := some { session, picture, title }
      pad := m.pad.map ({ · with latched := false }) }, [.soundClear])

/-- Pause, which drops the queued sound, or go on, without playing the time of the pause. -/
def setPaused (on : Bool) (m : Model) : Model × List Fx :=
  let ⟨game, pad, sound, size, backend⟩ := m
  match game with
  | none => (⟨none, pad, sound, size, backend⟩, [])
  | some game =>
    let clock := if game.paused && !on then game.clock.restart else game.clock
    (⟨some { game with paused := on, clock }, pad, sound, size, backend⟩,
      if on then [.soundClear] else [])

/-- Press the console's reset button before the next frame, in a pause when the game goes on. -/
def pressReset (m : Model) : Model :=
  { m with game := m.game.map ({ · with reset := true }) }

/-- Turn the sound on or off; off also drops the queued sound. -/
def setSound (on : Bool) (m : Model) : Model × List Fx :=
  ({ m with sound := on }, if on then [] else [.soundClear])

/-- A key: a button of the pad, or else P for pause and R for reset, with any modifier as in the
Tcl/Tk app. A repeated press of P or R does nothing. -/
def key (event : KeyEvent) (m : Model) : Model × List Fx :=
  if (Pad.button? m.backend event).isSome then
    ({ m with pad := m.pad.key m.backend event }, [])
  else if !event.down || event.repeat then (m, [])
  else match event.logical with
    | .character 'p' | .character 'P' =>
      let on := !m.paused
      setPaused on m
    | .character 'r' | .character 'R' => (pressReset m, [])
    | _ => (m, [])

/-- One message. The only command that is not an effect is `.quit`, when the window is closed. -/
def update {μ : Type} (msg : Msg) (m : Model) : Model × List (Cmd μ Fx) :=
  let run (result : Model × List Fx) : Model × List (Cmd μ Fx) := (result.1, result.2.map .app)
  match msg with
  | .frame info => run (frame info.time m)
  | .key event => run (key event m)
  | .window event =>
    ({ m with pad := m.pad.window event }, if event == .closeRequested then [.quit] else [])
  | .pause on => run (setPaused on m)
  | .reset => (pressReset m, [])
  | .sound on => run (setSound on m)
  | .size n => (if sizes.contains n then { m with size := n } else m, [])

/-! ## The scene -/

/-- What the other parts of the window put into it. The default is a window with only the game. -/
structure Places (μ : Type) where
  /-- The start screen at size `n`, shown while there is no game. -/
  start : Nat → View μ := fun n =>
    let size := windowSize n
    (Spacer.frame (width := some size.w) (height := some size.h)).background (Rgba.ofRgb 0 0 0)
  /-- The height of `bar` in pixels; 0 for a window without a menu bar of its own. -/
  barHeight : Nat := 0
  /-- The menu bar above the picture, shown if `barHeight` is not 0. -/
  bar : View μ := Spacer
  /-- Puts an open panel (a sheet, the file chooser, an open menu) over the window's view, which is
  given with its size. -/
  panel : Size → View μ → View μ := fun _ base => base
  /-- The file chooser is open; see `shownSize`. -/
  chooserOpen : Bool := false

/-- "Paused" in white on a black box with a white outline, for a picture of size `n`. -/
def pausedBox {μ : Type} (n : Nat) : View μ :=
  let white := Rgba.ofRgb 255 255 255
  let text : View μ :=
    Start.sized ((Text "Paused").font .title |>.foreground white) (Start.bigText n) .title
  let side : Len := .ofPx (8 * n)
  let edge : Len := .ofPx (4 * n)
  (text.insets { top := edge, bottom := edge, leading := side, trailing := side }
    |>.background (Rgba.ofRgb 0 0 0)).padding 1 |>.background white

/-- The game's picture at the largest whole zoom that fits the place it is given, black around it,
with the "Paused" box in the middle while it is paused. -/
def gameView {μ : Type} (n : Nat) (picture : Option PixelStore) (paused : Bool) : View μ :=
  let picture : View μ := match picture with
    | some store => PixelView.ofStore store .integerNearest (size := some (windowSize n))
        (label := some "Game picture")
    | none => Spacer.background (Rgba.ofRgb 0 0 0)
  if paused then picture.overlay (pausedBox n) else picture

/-- What is in the window: the game or the start screen, below the menu bar if there is one, and
an open panel over all of it. -/
def view {μ : Type} (places : Places μ) (m : Model) : View μ :=
  let n := shownSize m.size places.chooserOpen
  let main : View μ := match m.game with
    | some game => gameView n game.picture game.paused
    | none => places.start n
  let whole : View μ := if places.barHeight == 0 then main else
    let size := windowSize n
    VStack (spacing := 0) do
      places.bar.frame (width := some size.w) (height := some (.ofPx places.barHeight))
      main.frame (width := some size.w) (height := some size.h)
  places.panel (windowSize n places.barHeight) whole

/-- The window: its title, what is in it, and its fixed size. -/
def scene {μ : Type} (places : Places μ) (m : Model) : Scene μ :=
  let size := windowSize (shownSize m.size places.chooserOpen) places.barHeight
  { Window m.title (view places m) with options := fixedSize size }

/-! ## Subscriptions and the program -/

/-- Whether frame messages are needed: a game runs, or a key was let go and the pad waits to see
whether it stays up. Otherwise the window sleeps, as nothing in it changes. -/
def needsFrames (m : Model) : Bool :=
  (m.loaded && !m.paused) || Pad.Button.all.any fun button =>
    match (m.pad.get button).hold with
    | .releasing _ => true
    | _ => false

/-- The shell's subscriptions, for a program whose messages wrap `Msg` with `wrap`. -/
def subscriptions {μ : Type} (wrap : Msg → μ) (m : Model) : List (LeanGtk.Sub μ) :=
  let always := [.rawKeys (wrap ∘ .key), .windowEvents (wrap ∘ .window)]
  if needsFrames m then .frames (wrap ∘ .frame) :: always else always

/-- The window with only the game screen, from a first model without a game. A program that begins
with a game gets its model from `start` and hands it to `Runtime.startOwned`: a session in `init`
would have a second owner. The host's `interval` must be `Pace.period`. -/
def program (first : Model) (places : Model → Places Msg := fun _ => {}) :
    Program Model Msg Fx Empty where
  init := (first, [])
  update := update
  scene m := scene (places m) m
  subscriptions := subscriptions id

end GUI.Shell
