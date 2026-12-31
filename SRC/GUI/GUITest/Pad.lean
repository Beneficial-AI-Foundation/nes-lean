import CODE.Play.Core
import GUI.Pad
import GUITest.Kit

/-!
# Tests of `GUI.Pad`: the keyboard as controller 1 (GUI_PLAN.md section 4, row 4)

One test for each rule, and `pad.reference`, which compares the module with a second
implementation of the rules on long made-up key sequences. Times are nanoseconds; `ms` writes them.
-/

namespace GUITest.Pad

open LeanGtk
open GUI.Pad

/-- Milliseconds as nanoseconds. -/
private def ms (n : Nat) : Instant := n * 1000000

/-- A key event of X11 with this code. The key types nothing. -/
private def event (code : UInt32) (down : Bool) : KeyEvent :=
  { physical := code, logical := .other 0, down }

/-- The X11 codes the tests press, written out by hand. -/
private def x : UInt32 := 53
private def z : UInt32 := 52
private def tab : UInt32 := 23
private def rightShift : UInt32 := 62
private def upKey : UInt32 := 111
private def downKey : UInt32 := 116
private def leftKey : UInt32 := 113
private def rightKey : UInt32 := 114

/-- Press a key. -/
private def press (s : State) (code : UInt32) : State := s.key .x11 (event code true)

/-- Let a key go at a known time, or at a time nobody told. -/
private def letGo (s : State) (code : UInt32) (at? : Option Instant := none) : State :=
  s.key .x11 (event code false) at?

/-- Poll at a time and check the buttons; gives the pad after the poll. -/
private def expect (what : String) (s : State) (now : Instant) (buttons : UInt32) : IO State := do
  let (found, s) := s.poll now
  check s!"{what}: buttons {buttons}, found {found}" (found == buttons)
  return s

/-- The whole key table written out a second time: the key, the bit of `Play.frame`, and the code
on X11, on Wayland, on macOS and on Windows. -/
private def expected : List (String × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) :=
  [ ("X", 1, 53, 45, 7, 0x2D), ("Z", 2, 52, 44, 6, 0x2C), ("Tab", 4, 23, 15, 48, 0x0F),
    ("Right Shift", 4, 62, 54, 60, 0x36), ("Enter", 8, 36, 28, 36, 0x1C),
    ("Keypad Enter", 8, 104, 96, 76, 0x11C), ("Up", 16, 111, 103, 126, 0x148),
    ("Down", 32, 116, 108, 125, 0x150), ("Left", 64, 113, 105, 123, 0x14B),
    ("Right", 128, 114, 106, 124, 0x14D) ]

/-- Every key of the table presses its button on every backend, and no other code up to 65535
presses any. The bits reach the emulator: `Play.frame` puts the polled buttons on controller 1. -/
def keys : Case where
  name := "pad.keys"
  run := do
    check "the table has these ten keys" (bindings.map (·.key) == expected.map (·.1))
    for (backend, codeOf) in
        [(Backend.x11, fun (k : UInt32 × UInt32 × UInt32 × UInt32) => k.1),
         (Backend.wayland, fun k => k.2.1), (Backend.mac, fun k => k.2.2.1),
         (Backend.win, fun k => k.2.2.2)] do
      for code in [:65536] do
        let code := code.toUInt32
        let wanted := (expected.find? fun (_, _, codes) => codeOf codes == code).map (·.2.1)
        let found := (button? backend (event code true)).map (·.bit)
        check s!"{repr backend}, code {code}: {wanted}, found {found}" (found == wanted)
      for (name, bit, codes) in expected do
        let s := ({} : State).key backend (event (codeOf codes) true)
        discard <| expect s!"{repr backend}, {name}" s 0 bit
    let header := #[0x4E, 0x45, 0x53, 0x1A, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let game := ByteArray.mk (header ++ Array.replicate (16384 + 8192) 0)
    let session ← get "blank game" (Play.load game)
    let session := Play.frame session ((press (press {} x) rightKey).poll 0).1
    check "X and Right are A and Right of controller 1" (session.nes.pads.live1 == 0x81)

/-- X and Z go by the letter a key types, in either case, wherever the layout has it; keys that
type a letter outside ASCII go by their place. P and R are not keys of the pad. -/
def layout : Case where
  name := "pad.layout"
  run := do
    let button (code : UInt32) (c : Char) :=
      button? .x11 { physical := code, logical := .character c, down := true }
    check "x and X are A" (button 53 'x' == some .a && button 53 'X' == some .a)
    check "z and Z are B" (button 52 'z' == some .b && button 52 'Z' == some .b)
    check "on a French keyboard Z is where W is on a US one, and W is not B"
      (button 25 'z' == some .b && button 52 'w' == none)
    check "on a Russian keyboard the places of X and Z count"
      (button 53 'ч' == some .a && button 52 'я' == some .b)
    check "p and r are free" (button 33 'p' == none && button 27 'r' == none)
    check "left Shift is free"
      (button? .x11 { physical := 50, logical := .shift, down := true } == none)
    check "a free key changes nothing" (press (press {} x) 33 == press {} x)

/-- A pressed key stays pressed, poll after poll, together with others, until it is let go. -/
def held : Case where
  name := "pad.held"
  run := do
    let mut s ← expect "nothing pressed" {} 0 0
    s := press (press s x) rightKey
    for i in [:600] do
      s ← expect s!"X and Right held, poll {i}" s (ms (17 * i)) 0x81

/-- A tap pressed and let go between two polls is seen by the next poll, even when that comes so
late that the release counts at once; then by that one poll only. -/
def tap : Case where
  name := "pad.tap"
  run := do
    let s ← expect "before the tap" {} 0 0
    let s := letGo (press s x) x (some (ms 5))
    let s := s.settle (ms 100)
    let s ← expect "the poll after the tap" s (ms 100) 1
    discard <| expect "the poll after that" s (ms 100) 0

/-- A release counts after 30 ms and not a nanosecond before. Without a time of its own it is
counted from the next look at the clock. -/
def release : Case where
  name := "pad.release"
  run := do
    let s ← expect "pressed" (press {} x) 0 1
    let s := letGo s x (some (ms 10))
    let s ← expect "1 ns before 30 ms are over" s (ms 40 - 1) 1
    discard <| expect "after 30 ms" s (ms 40) 0
    let s ← expect "pressed" (press {} x) 0 1
    let s := letGo s x
    let s ← expect "the first look at the clock" s (ms 50) 1
    let s ← expect "1 ns before 30 ms are over" s (ms 80 - 1) 1
    discard <| expect "after 30 ms" s (ms 80) 0
    -- In a pause there are no polls; `settle` keeps the time.
    let s ← expect "pressed" (press {} x) 0 1
    let s := ((letGo s x).settle (ms 20)).settle (ms 50)
    discard <| expect "let go in a pause" s (ms 1000) 0

/-- A key held for ten seconds under X11 auto-repeat, which sends a release and a press every
33 ms, never drops out: not when the two come together, not when polls fall between them, and with
or without times on the events. -/
def autoRepeat : Case where
  name := "pad.autorepeat"
  run := do
    for timed in [true, false] do
      for gap in [0, 1, 17, 29] do
        let mut s := press {} rightKey
        for t in [:10000] do
          if t ≥ 500 && t % 33 == 0 then
            s := letGo s rightKey (if timed then some (ms t) else none)
          if t ≥ 500 + gap && (t - gap) % 33 == 0 then
            s := s.key .x11 { event rightKey true with «repeat» := true }
          if t % 4 == 0 then
            s ← expect s!"{gap} ms between release and press, at {t} ms" s (ms t) 0x80

/-- Opposite directions cancel each other and nothing else, a tap included; when one is let go the
other one counts again. -/
def opposite : Case where
  name := "pad.opposite"
  run := do
    let s ← expect "Left and Right with X" (press (press (press {} leftKey) rightKey) x) 0 0x01
    let s := letGo s leftKey (some 0)
    discard <| expect "Right after Left is let go" s (ms 30) 0x81
    discard <| expect "Up and Down with Left" (press (press (press {} upKey) downKey) leftKey) 0 0x40
    discard <| expect "Up and Right do not cancel" (press (press {} upKey) rightKey) 0 0x90
    let s ← expect "Up held" (press {} upKey) 0 0x10
    let s ← expect "a tap of Down" (letGo (press s downKey) downKey (some 0)) (ms 30) 0
    discard <| expect "Up after the tap" s (ms 31) 0x10
    for bits in [:256] do
      let found := cancelOpposites bits.toUInt32
      let vertical := if bits / 16 % 4 == 3 then 0 else bits / 16 % 4
      let horizontal := if bits / 64 == 3 then 0 else bits / 64
      check s!"buttons {bits} without opposites, found {found}"
        (found.toNat == bits % 16 + 16 * vertical + 64 * horizontal)

/-- When the window loses the keyboard every button is up at once: held, waiting tap or running
release. Gaining it changes nothing, and a key works again afterwards. -/
def focus : Case where
  name := "pad.focus"
  run := do
    let s ← expect "X held" (press {} x) 0 1
    let s := letGo (press (press s z) upKey) upKey (some 0)
    for lost in [WindowEvent.focus false, .unmapped, .disconnected, .closed] do
      discard <| expect s!"after {repr lost}" (s.window lost) 1 0
    for other in [WindowEvent.focus true, .mapped, .expose, .closeRequested] do
      discard <| expect s!"after {repr other}" (s.window other) 1 0x13
    let s := s.window (.focus false)
    let s ← expect "a late release of X" (letGo s x (some 1)) 2 0
    discard <| expect "X pressed again" (press s x) 3 1

/-- Tab and the right Shift key are one button, as in the C: with both held, letting either go
releases Select after 30 ms, and a new press (a repeat of the other key too) keeps or brings it
back. -/
def twoKeys : Case where
  name := "pad.twokeys"
  run := do
    for (first, second) in [(tab, rightShift), (rightShift, tab)] do
      let s ← expect "both held" (press (press {} first) second) 0 4
      let s := letGo s first (some 0)
      let s ← expect "one let go" s (ms 29) 4
      discard <| expect "the other one repeats in time" (press s second) (ms 200) 4
      let s ← expect "30 ms after one was let go" s (ms 30) 0
      let s ← expect "the other one repeats later" (press s second) (ms 40) 4
      let s := letGo s second (some (ms 40))
      discard <| expect "both let go" s (ms 70) 0

/-! ## Against a second implementation -/

/-- The same rules written with bits and one time for each button, as in the C of the first version of the app. -/
private structure Reference where
  held : UInt32 := 0
  latched : UInt32 := 0
  releasing : UInt32 := 0
  releasedAt : Array Nat := Array.replicate 8 0

/-- The button with this index goes down or up. -/
private def Reference.key (r : Reference) (index : Nat) (down : Bool) (now : Nat) : Reference :=
  let bit : UInt32 := 1 <<< index.toUInt32
  if down then
    { r with held := r.held ||| bit, latched := r.latched ||| bit,
             releasing := r.releasing &&& ~~~bit }
  else { r with releasing := r.releasing ||| bit, releasedAt := r.releasedAt.set! index now }

/-- The buttons for the next frame. -/
private def Reference.poll (r : Reference) (now : Nat) : UInt32 × Reference := Id.run do
  let mut r := r
  for i in [:8] do
    let bit : UInt32 := 1 <<< i.toUInt32
    if r.releasing &&& bit != 0 && now - r.releasedAt[i]! ≥ 30000000 then
      r := { r with held := r.held &&& ~~~bit, releasing := r.releasing &&& ~~~bit }
  let mut buttons := r.held ||| r.latched
  if buttons &&& 0x30 == 0x30 then buttons := buttons &&& ~~~0x30
  if buttons &&& 0xC0 == 0xC0 then buttons := buttons &&& ~~~0xC0
  return (buttons, { r with latched := 0 })

/-- 200 000 made-up steps (a key of the table goes up or down, the pad is polled, now and then the
window loses the keyboard), 0 to 15 ms apart: at every poll the buttons are those of the reference. -/
def reference : Case where
  name := "pad.reference"
  run := do
    let mut seed : UInt64 := 2024
    let mut now := 0
    let mut s : State := {}
    let mut r : Reference := {}
    let mut polls := 0
    let mut seen : UInt32 := 0
    for step in [:200000] do
      seed := seed * 6364136223846793005 + 1442695040888963407
      let dice := (seed >>> 33).toNat
      now := now + dice % 16 * 1000000
      let choice := dice / 16 % 100
      let key := dice / 1600 % 10
      if choice < 50 then
        let (_, bit, code, _) := expected[key]!
        let down := dice / 16000 % 2 == 0
        s := s.key .x11 (event code down) (some now)
        r := r.key bit.toNat.log2 down now
      else if choice < 99 then
        let (found, s') := s.poll now
        let (wanted, r') := r.poll now
        check s!"step {step}: buttons {wanted}, found {found}" (found == wanted)
        s := s'
        r := r'
        polls := polls + 1
        seen := seen ||| found
      else
        s := s.window (.focus false)
        r := { r with held := 0, latched := 0, releasing := 0 }
    check s!"many polls ({polls}) and every button seen ({seen})" (polls > 90000 && seen == 0xFF)

end GUITest.Pad
