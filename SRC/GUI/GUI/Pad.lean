import LeanGtk.Event.Input
import LeanGtk.App.Activation

/-!
# The keyboard as controller 1 (GUI_PLAN.md section 4, row 4)

Pure: key transitions and window events go in, and once per emulated frame `State.poll` gives the
buttons as `Play.frame` takes them. The rules:

* the arrow keys are the control pad, X is A, Z is B, Enter (either one) is Start, Tab or the
  right Shift key is Select;
* a button pressed since the last poll counts for the next one, so a tap shorter than a frame
  reaches the game;
* a release counts only after 30 ms without a new press, because X11 may repeat a held key as a
  release and a press;
* opposite directions cancel each other;
* nothing stays pressed when the window loses the keyboard.

The state is kept for each button, not for each key. So lean-gtk's `KeyState`, which
keeps the keys, is not used: with Tab and the right Shift key both held, letting go of either one
releases Select, until a key of Select is pressed (or repeated) again.

## Time

A time is an `Instant`: nanoseconds of the clock of lean-gtk's `FrameInfo.time`. Key events of
lean-gtk carry no time, so a release may come in without one; the next `settle` or `poll` then
gives it its own time. That is never too early, so a held key cannot drop out, and late by at
most one frame of the display.

## Use in the shell

* `.rawKeys`: `state.key backend event`. When `button? backend event` is `none`, the key is free
  for something else (P, R).
* `.windowEvents`: `state.window event`.
* `.frames`: `state.settle info.time` for every message, also while the game is paused, so that a
  key let go in the pause is up when the game goes on; then `state.poll info.time` once for each
  emulated frame.
* When something inside the window takes the keyboard (a sheet, the file chooser), no window
  event says so: call `state.releaseAll`.
-/

namespace GUI.Pad

open LeanGtk

/-- The buttons of a controller, in the order of the bits of `Play.frame`. -/
inductive Button where
  | a | b | select | start | up | down | left | right
  deriving DecidableEq, Repr, Inhabited

/-- Every button, bit 0 first. -/
def Button.all : List Button := [.a, .b, .select, .start, .up, .down, .left, .right]

/-- The button's bit in the second argument of `Play.frame`. -/
def Button.bit : Button → UInt32
  | .a => 0x01
  | .b => 0x02
  | .select => 0x04
  | .start => 0x08
  | .up => 0x10
  | .down => 0x20
  | .left => 0x40
  | .right => 0x80

/-! ## Keys -/

/-- The window systems of lean-gtk. Each numbers the physical keys in its own way. -/
inductive Backend where
  | x11 | wayland | mac | win
  deriving DecidableEq, Repr, Inhabited

/-- One key of the pad: its button and its physical code on each backend. -/
structure Binding where
  /-- The key's name on a US keyboard. -/
  key : String
  /-- The button it presses. -/
  button : Button
  /-- The X11 key code: on Linux the evdev code plus 8. -/
  x11 : UInt32
  /-- The Linux evdev code, which Wayland reports. -/
  wayland : UInt32
  /-- The macOS virtual key code. -/
  mac : UInt32
  /-- The Windows scan code, plus 0x100 for a key with the extended prefix. -/
  win : UInt32
  deriving Repr

/-- The physical code of the key on a backend. -/
def Binding.code (k : Binding) : Backend → UInt32
  | .x11 => k.x11
  | .wayland => k.wayland
  | .mac => k.mac
  | .win => k.win

/-- Every key of the pad with its physical codes. On macOS lean-gtk cannot tell the two Shift keys
apart when both are held, so there the right one may then seem to stay pressed. -/
def bindings : List Binding := [
  { key := "X",           button := .a,      x11 := 53,  wayland := 45,  mac := 7, win := 0x2D },
  { key := "Z",           button := .b,      x11 := 52,  wayland := 44,  mac := 6, win := 0x2C },
  { key := "Tab",         button := .select, x11 := 23,  wayland := 15,  mac := 48, win := 0x0F },
  { key := "Right Shift", button := .select, x11 := 62,  wayland := 54,  mac := 60, win := 0x36 },
  { key := "Enter",       button := .start,  x11 := 36,  wayland := 28,  mac := 36, win := 0x1C },
  { key := "Keypad Enter", button := .start, x11 := 104, wayland := 96,  mac := 76, win := 0x11C },
  { key := "Up",          button := .up,     x11 := 111, wayland := 103, mac := 126, win := 0x148 },
  { key := "Down",        button := .down,   x11 := 116, wayland := 108, mac := 125, win := 0x150 },
  { key := "Left",        button := .left,   x11 := 113, wayland := 105, mac := 123, win := 0x14B },
  { key := "Right",       button := .right,  x11 := 114, wayland := 106, mac := 124, win := 0x14D } ]

/-- The button of a physical key, by the table alone. -/
def physical? (backend : Backend) (code : UInt32) : Option Button :=
  (bindings.find? (·.code backend == code)).map (·.button)

/-- The button a key event is for, if any. A key that types an ASCII character goes by that
character: X and Z are the keys with those letters on them, wherever the keyboard
layout has them. Every other key goes by its place in the table; this includes the keys at X and Z
when they type a letter outside ASCII, so that a Greek or Russian layout can play too. -/
def button? (backend : Backend) (event : KeyEvent) : Option Button :=
  match event.logical with
  | .character c =>
    if c == 'x' || c == 'X' then some .a
    else if c == 'z' || c == 'Z' then some .b
    else if c.toNat < 128 then none
    else physical? backend event.physical
  | _ => physical? backend event.physical

/-! ## Buttons -/

/-- How long a release must last before it counts: 30 ms, in nanoseconds. -/
def releaseDelay : Duration := 30000000

/-- Whether a button is held. -/
inductive Hold where
  /-- Not pressed. -/
  | up
  /-- Pressed. -/
  | down
  /-- Let go at a time, or since the last look at the clock (`none`), and still counted as
  pressed until `releaseDelay` has passed. -/
  | releasing (since : Option Instant)
  deriving DecidableEq, Repr, Inhabited

/-- One button between two polls. -/
structure ButtonState where
  /-- Whether it is held now. -/
  hold : Hold := .up
  /-- Whether it was pressed since the last poll. -/
  latched : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace ButtonState

/-- A key of the button went down, or repeated. -/
def press (_ : ButtonState) : ButtonState := { hold := .down, latched := true }

/-- A key of the button went up, at time `at?` if that is known. -/
def release (s : ButtonState) (at? : Option Instant) : ButtonState :=
  match s.hold with
  | .up => s
  | _ => { s with hold := .releasing at? }

/-- Look at the clock: a release without a time gets this one, and a release that has lasted
`releaseDelay` counts. -/
def settle (s : ButtonState) (now : Instant) : ButtonState :=
  match s.hold with
  | .releasing none => { s with hold := .releasing (some now) }
  | .releasing (some since) => if now - since ≥ releaseDelay then { s with hold := .up } else s
  | _ => s

/-- Whether the game sees the button pressed. -/
def pressed (s : ButtonState) : Bool := s.latched || s.hold != .up

end ButtonState

/-- The keyboard's pad: the state of each button. `{}` has nothing pressed. -/
structure State where
  a : ButtonState := {}
  b : ButtonState := {}
  select : ButtonState := {}
  start : ButtonState := {}
  up : ButtonState := {}
  down : ButtonState := {}
  left : ButtonState := {}
  right : ButtonState := {}
  deriving DecidableEq, Repr, Inhabited

/-- `buttons` without opposite directions: when Up and Down are both in it neither stays, and the
same for Left and Right. A real control pad cannot press both, and some games break if it does. -/
def cancelOpposites (buttons : UInt32) : UInt32 :=
  let buttons := if buttons &&& 0x30 == 0x30 then buttons &&& ~~~0x30 else buttons
  if buttons &&& 0xC0 == 0xC0 then buttons &&& ~~~0xC0 else buttons

namespace State

/-- The state of one button. -/
def get (s : State) : Button → ButtonState
  | .a => s.a
  | .b => s.b
  | .select => s.select
  | .start => s.start
  | .up => s.up
  | .down => s.down
  | .left => s.left
  | .right => s.right

/-- Change the state of one button. -/
def modify (s : State) (f : ButtonState → ButtonState) : Button → State
  | .a => { s with a := f s.a }
  | .b => { s with b := f s.b }
  | .select => { s with select := f s.select }
  | .start => { s with start := f s.start }
  | .up => { s with up := f s.up }
  | .down => { s with down := f s.down }
  | .left => { s with left := f s.left }
  | .right => { s with right := f s.right }

/-- Change the state of every button. -/
def map (s : State) (f : ButtonState → ButtonState) : State where
  a := f s.a
  b := f s.b
  select := f s.select
  start := f s.start
  up := f s.up
  down := f s.down
  left := f s.left
  right := f s.right

/-- Take in one key event, a repeated press included. A key that is not of the pad changes
nothing. `at?` is the time of the event, for a caller that knows it. -/
def key (s : State) (backend : Backend) (event : KeyEvent) (at? : Option Instant := none) :
    State :=
  match button? backend event with
  | none => s
  | some button => s.modify (if event.down then (·.press) else (·.release at?)) button

/-- Nothing is pressed any more, and no tap is waiting. -/
def releaseAll (_ : State) : State := {}

/-- Take in one window event: when the window loses the keyboard, is hidden, or is gone, its keys
may be let go without a word, so all are released. -/
def window (s : State) (event : WindowEvent) : State :=
  if (RawEvent.window event).resets then s.releaseAll else s

/-- Look at the clock without a poll; see `ButtonState.settle`. Waiting taps stay. -/
def settle (s : State) (now : Instant) : State := s.map (·.settle now)

/-- The buttons the game would see, before opposite directions cancel. -/
def pressed (s : State) : UInt32 :=
  Button.all.foldl (fun bits button =>
    if (s.get button).pressed then bits ||| button.bit else bits) 0

/-- Read the pad for one emulated frame: the second argument of `Play.frame` (bits 0 to 7), and
the pad with its waiting taps used up. -/
def poll (s : State) (now : Instant) : UInt32 × State :=
  let s := s.settle now
  (cancelOpposites s.pressed, s.map ({ · with latched := false }))

end State

end GUI.Pad
