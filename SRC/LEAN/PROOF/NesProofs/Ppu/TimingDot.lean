import CODE.Nes.Ppu.Step
import PROOF.NesProofs.Ppu.Timing
import SPEC.NesSpec.Model.Ppu.Dots

/-!
# `Nes.Ppu.Proofs.TimingDot` — T-PPU-1 and T-PPU-5 on the dot the console runs

`Nes.Ppu.Proofs.Timing` and `Nes.Ppu.Proofs.Vblank` state frame timing and the end-of-frame
interrupt on `State.tick`, the timing half of a picture-chip dot. The console runs
`Nes.Ppu.dot`, which adds the rendering work (`render`) between `advance` and `dotEvents` and
samples rendering-enable into `renderLatch` at pre-render dot 338. This file proves the same
facts on `Nes.Ppu.dot` and on `dots` (`n` of them).

## Spec

* **Frame.** From `(0, 0)` on an even frame or with rendering disabled (`mask`), 89342 dots
  return to `(0, 0)` with the parity flipped (`T_PPU_1_frame_dots_dot`); on an odd frame with
  rendering enabled, 89341 dots (`T_PPU_1_odd_frame_dot`).
* **Flags.** The dot from `(241, 0)` reaches `(241, 1)`; unless a status read armed the
  suppression it sets vblank and frame-ready and drives the NMI line from `ctrl.7`
  (`T_PPU_1_vblank_set_dot`, `T_PPU_5_nmi_at_vblank_dot`). The dot from `(261, 0)` reaches
  `(261, 1)` and clears vblank, sprite-0 hit, sprite overflow and the NMI line
  (`T_PPU_1_vblank_clear_dot`).
* **Suppression.** After a `$2002` read at `(241, 0)`, for every `k ≤ 6821` (through `(261, 1)`)
  `k` dots leave vblank clear and the NMI line low (`T_PPU_5_suppress_dot`).
* **Enable.** A `$2000` write sets the NMI line to exactly `d.7 ∧ vblank`
  (`T_PPU_5_enable_exact`).

Method: `render` keeps the position, `ctrl`, `mask`, `renderLatch`, `suppressVbl`, `nmiOut` and
`frameReady`, and on lines 240–261 also `status`; so a dot moves the position as `advance`
does, and the `lin` lemmas of `Nes.Ppu.Proofs.Timing` carry over. The only difference from
`tick` is `renderLatch`, which is `rendering` (constant along a run) from pre-render dot 338 on.
-/

namespace Nes.Ppu.Proofs

open Nes.Ppu Nes.Ppu.State

/-! ### What the rendering half of a dot keeps -/

/-- Fields that `render` and its parts leave alone. -/
structure TdKeep (s t : State) : Prop where
  dot : t.dot = s.dot
  scanline : t.scanline = s.scanline
  frameOdd : t.frameOdd = s.frameOdd
  mask : t.mask = s.mask
  ctrl : t.ctrl = s.ctrl
  renderLatch : t.renderLatch = s.renderLatch
  suppressVbl : t.suppressVbl = s.suppressVbl
  nmiOut : t.nmiOut = s.nmiOut
  frameReady : t.frameReady = s.frameReady

private theorem TdKeep.refl (s : State) : TdKeep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem TdKeep.trans {a b c : State} (h1 : TdKeep a b) (h2 : TdKeep b c) : TdKeep a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
   h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9⟩
private theorem TdKeep.ite {c : Prop} [Decidable c] {s a b : State} (ha : TdKeep s a)
    (hb : TdKeep s b) : TdKeep s (if c then a else b) := by split <;> assumption

local macro "td_keep_tac" : tactic => `(tactic| ((repeat' split) <;>
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

private theorem td_keep_bgDot (rd) (s : State) : TdKeep s (bgDot rd s) := by
  unfold bgDot; td_keep_tac
private theorem td_keep_evalDot (s : State) : TdKeep s (Sprites.evalDot s) := by
  unfold Sprites.evalDot; dsimp only; td_keep_tac
private theorem td_keep_fetchDot (rd) (s : State) : TdKeep s (Sprites.fetchDot rd s) := by
  unfold Sprites.fetchDot; dsimp only; td_keep_tac
private theorem td_keep_pixel (pr b) (s : State) : TdKeep s (Render.pixel pr b s) := by
  unfold Render.pixel; dsimp only; td_keep_tac

private theorem td_keep_render (rd pr) (s : State) : TdKeep s (render rd pr s) := by
  have c1 : ∀ t, TdKeep s t → TdKeep s (bgDot rd t) := fun t h => h.trans (td_keep_bgDot rd t)
  have c2 : ∀ t, TdKeep s t → TdKeep s (Sprites.evalDot t) :=
    fun t h => h.trans (td_keep_evalDot t)
  have c3 : ∀ t, TdKeep s t → TdKeep s (Sprites.fetchDot rd t) :=
    fun t h => h.trans (td_keep_fetchDot rd t)
  have c4 : ∀ b t, TdKeep s t → TdKeep s (Render.pixel pr b t) :=
    fun b t h => h.trans (td_keep_pixel pr b t)
  have h1 : TdKeep s { s with a12 := busAddr s &&& 0x1000 != 0 } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold render
  dsimp only
  exact TdKeep.ite (c4 _ _ (TdKeep.ite (c3 _ (TdKeep.ite (c2 _ (c1 _ h1)) (c1 _ h1)))
    (TdKeep.ite (c2 _ (c1 _ h1)) (c1 _ h1)))) (c4 _ _ h1)

/-! ### Status on lines 240–261 -/

private theorem td_status_bgDot (rd) (s : State) : (bgDot rd s).status = s.status := by
  unfold bgDot; (repeat' split) <;> rfl
private theorem td_status_fetchDot (rd) (s : State) : (Sprites.fetchDot rd s).status = s.status := by
  unfold Sprites.fetchDot; dsimp only; (repeat' split) <;> rfl

private theorem td_ge240 {y : UInt16} (h : 240 ≤ y.toNat) : y ≥ 240 := by
  rw [ge_iff_le, UInt16.le_iff_toNat_le]; exact h
private theorem td_not_lt240 {y : UInt16} (h : 240 ≤ y.toNat) : ¬ (y < 240) := by
  rw [UInt16.lt_iff_toNat_lt]; have : (240 : UInt16).toNat = 240 := rfl; omega

private theorem td_pixel_off (pr b) (s : State) (h : 240 ≤ s.scanline.toNat) :
    Render.pixel pr b s = s := by
  unfold Render.pixel; dsimp only
  simp [td_ge240 h]

/-- On lines 240–261 the rendering half of a dot keeps `status`. -/
private theorem td_status_render (rd pr) (s : State) (h : 240 ≤ s.scanline.toNat) :
    (render rd pr s).status = s.status := by
  unfold render
  dsimp only
  generalize hs0 : ({ s with a12 := busAddr s &&& 0x1000 != 0 } : State) = s0
  have h0 : 240 ≤ s0.scanline.toNat ∧ s0.status = s.status := by subst hs0; exact ⟨h, rfl⟩
  split
  · generalize hs1 : bgDot rd s0 = s1
    have h1 : 240 ≤ s1.scanline.toNat ∧ s1.status = s.status := by
      subst hs1; rw [(td_keep_bgDot rd s0).scanline, td_status_bgDot]; exact h0
    simp only [td_not_lt240 h1.1, ↓reduceIte]
    split
    · rw [td_pixel_off _ _ _ (by rw [(td_keep_fetchDot rd s1).scanline]; exact h1.1),
        td_status_fetchDot]; exact h1.2
    · rw [td_pixel_off _ _ _ h1.1]; exact h1.2
  · rw [td_pixel_off _ _ _ h0.1]; exact h0.2

/-! ### One dot -/

theorem td_dot_unfold (rd pr) (s : State) :
    Nes.Ppu.dot rd pr s =
      if (dotEvents (render rd pr s.advance)).scanline == 261 &&
          (dotEvents (render rd pr s.advance)).dot == 338 then
        { dotEvents (render rd pr s.advance) with
          renderLatch := (dotEvents (render rd pr s.advance)).rendering }
      else dotEvents (render rd pr s.advance) := rfl

/-- Fields of a dot that come from `dotEvents (render (advance s))` unchanged. -/
theorem td_dot_fields (rd pr) (s : State) :
    (Nes.Ppu.dot rd pr s).dot = (dotEvents (render rd pr s.advance)).dot ∧
    (Nes.Ppu.dot rd pr s).scanline = (dotEvents (render rd pr s.advance)).scanline ∧
    (Nes.Ppu.dot rd pr s).frameOdd = (dotEvents (render rd pr s.advance)).frameOdd ∧
    (Nes.Ppu.dot rd pr s).mask = (dotEvents (render rd pr s.advance)).mask ∧
    (Nes.Ppu.dot rd pr s).status = (dotEvents (render rd pr s.advance)).status ∧
    (Nes.Ppu.dot rd pr s).nmiOut = (dotEvents (render rd pr s.advance)).nmiOut ∧
    (Nes.Ppu.dot rd pr s).frameReady = (dotEvents (render rd pr s.advance)).frameReady := by
  rw [td_dot_unfold]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A dot moves `(dot, scanline, frameOdd)` as `advance` and keeps `mask`. -/
theorem td_dot_pos (rd pr) (s : State) :
    (Nes.Ppu.dot rd pr s).dot = s.advance.dot ∧
    (Nes.Ppu.dot rd pr s).scanline = s.advance.scanline ∧
    (Nes.Ppu.dot rd pr s).frameOdd = s.advance.frameOdd ∧
    (Nes.Ppu.dot rd pr s).mask = s.mask := by
  have f := td_dot_fields rd pr s
  have k := td_keep_render rd pr s.advance
  have e := dotEvents_pos (render rd pr s.advance)
  have a := advance_regs s
  exact ⟨f.1.trans (e.1.trans k.dot), f.2.1.trans (e.2.1.trans k.scanline),
    f.2.2.1.trans (e.2.2.1.trans k.frameOdd),
    f.2.2.2.1.trans (e.2.2.2.1.trans (k.mask.trans a.2.2.2.1))⟩

theorem td_lin_dot (rd pr) (s : State) : lin (Nes.Ppu.dot rd pr s) = lin s.advance := by
  unfold lin; rw [(td_dot_pos rd pr s).1, (td_dot_pos rd pr s).2.1]

theorem td_valid_dot (rd pr) (s : State) : Valid (Nes.Ppu.dot rd pr s) ↔ Valid s.advance := by
  unfold Valid; rw [(td_dot_pos rd pr s).1, (td_dot_pos rd pr s).2.1]

private theorem td_renderLatch_pre (rd pr) (s : State) :
    (dotEvents (render rd pr s.advance)).renderLatch = s.renderLatch ∧
    (dotEvents (render rd pr s.advance)).mask = s.mask := by
  have k := td_keep_render rd pr s.advance
  have hl : (dotEvents (render rd pr s.advance)).renderLatch = (render rd pr s.advance).renderLatch := by
    unfold dotEvents; (repeat' split) <;> rfl
  have ha : s.advance.renderLatch = s.renderLatch := by
    unfold advance; (repeat' split) <;> rfl
  exact ⟨hl.trans (k.renderLatch.trans ha),
    (dotEvents_pos _).2.2.2.1.trans (k.mask.trans (advance_regs s).2.2.2.1)⟩

/-- The dot that reaches `(261, 338)` latches rendering-enable. -/
theorem td_latch_set (rd pr) (s : State) (hl : (Nes.Ppu.dot rd pr s).scanline = 261)
    (hd : (Nes.Ppu.dot rd pr s).dot = 338) :
    (Nes.Ppu.dot rd pr s).renderLatch = s.rendering := by
  have f := td_dot_fields rd pr s
  have p := td_renderLatch_pre rd pr s
  rw [f.2.1] at hl; rw [f.1] at hd
  rw [td_dot_unfold, hl, hd]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold State.rendering; rw [p.2]

/-- Any other dot keeps the latch. -/
theorem td_latch_keep (rd pr) (s : State)
    (h : ¬ ((Nes.Ppu.dot rd pr s).scanline = 261 ∧ (Nes.Ppu.dot rd pr s).dot = 338)) :
    (Nes.Ppu.dot rd pr s).renderLatch = s.renderLatch := by
  have f := td_dot_fields rd pr s
  have p := td_renderLatch_pre rd pr s
  rw [f.2.1, f.1] at h
  rw [td_dot_unfold]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact absurd hc h
  · exact p.1

theorem td_dot_step (rd pr) (s : State) (hv : Valid s) (h1 : lin s + 1 < 89342)
    (h2 : ¬ (lin s = 89340 ∧ s.frameOdd = true ∧ s.renderLatch = true)) :
    lin (Nes.Ppu.dot rd pr s) = lin s + 1 ∧ Valid (Nes.Ppu.dot rd pr s) ∧
      (Nes.Ppu.dot rd pr s).frameOdd = s.frameOdd ∧ (Nes.Ppu.dot rd pr s).mask = s.mask := by
  have a := advance_step s hv h1 h2
  rw [td_lin_dot, td_valid_dot, (td_dot_pos rd pr s).2.2.1, (td_dot_pos rd pr s).2.2.2]
  exact ⟨a.1, a.2.1, a.2.2, rfl⟩

/-! ### Runs of dots -/

theorem td_dots_succ (rd pr) (n : Nat) (s : State) :
    dots rd pr (n + 1) s = dots rd pr n (Nes.Ppu.dot rd pr s) := rfl

theorem td_dots_one (rd pr) (s : State) : dots rd pr 1 s = Nes.Ppu.dot rd pr s := rfl

theorem td_dots_add (rd pr) (m n : Nat) (s : State) :
    dots rd pr (m + n) s = dots rd pr n (dots rd pr m s) := by
  induction m generalizing s with
  | zero => simp [dots]
  | succ m ih => rw [Nat.succ_add, td_dots_succ, td_dots_succ, ih]

/-- `k` dots that stay before the odd-frame skip point advance `lin` by `k`. -/
theorem td_dots_lin (rd pr) (k : Nat) (s : State) (hv : Valid s) (h : lin s + k ≤ 89340) :
    lin (dots rd pr k s) = lin s + k ∧ Valid (dots rd pr k s) ∧
      (dots rd pr k s).frameOdd = s.frameOdd ∧ (dots rd pr k s).mask = s.mask := by
  induction k generalizing s with
  | zero => exact ⟨(Nat.add_zero _).symm, hv, rfl, rfl⟩
  | succ k ih =>
    have hs := td_dot_step rd pr s hv (by omega) (by omega)
    have := ih _ hs.2.1 (by omega)
    rw [td_dots_succ, this.1, hs.1, this.2.2.1, hs.2.2.1, this.2.2.2, hs.2.2.2]
    exact ⟨by omega, this.2.1, rfl, rfl⟩

private theorem td_pos_of_lin (s : State) (hv : Valid s) (n : Nat) (h : lin s = n) :
    s.dot.toNat = n % 341 ∧ s.scanline.toNat = n / 341 := by
  unfold Valid lin at *; omega

private theorem td_u16 {x : UInt16} {n : Nat} (h : x.toNat = n) (hn : n < 65536) :
    x = n.toUInt16 := by
  rw [← UInt16.toNat_inj, h]; simp; omega

/-- The first 89340 dots of a frame from `(0, 0)` reach `(261, 339)` with the latch equal to
rendering-enable. -/
private theorem td_to_339 (rd pr) (s : State) (hd : s.dot = 0) (hl : s.scanline = 0) :
    lin (dots rd pr 89340 s) = 89340 ∧ Valid (dots rd pr 89340 s) ∧
      (dots rd pr 89340 s).frameOdd = s.frameOdd ∧
      (dots rd pr 89340 s).renderLatch = s.rendering := by
  have hv : Valid s := by unfold Valid; simp [hd, hl]
  have h0 : lin s = 0 := by unfold lin; simp [hd, hl]
  have r1 := td_dots_lin rd pr 89338 s hv (by omega)
  -- the dot reaching (261, 338)
  have r2 := td_dot_step rd pr _ r1.2.1 (by omega) (by omega)
  have p2 := td_pos_of_lin _ r2.2.1 89339 (by omega)
  have l2 := td_latch_set rd pr (dots rd pr 89338 s)
    (by rw [← UInt16.toNat_inj, p2.2]; rfl) (by rw [← UInt16.toNat_inj, p2.1]; rfl)
  -- the dot reaching (261, 339)
  have r3 := td_dot_step rd pr _ r2.2.1 (by omega) (by omega)
  have p3 := td_pos_of_lin _ r3.2.1 89340 (by omega)
  have l3 := td_latch_keep rd pr (Nes.Ppu.dot rd pr (dots rd pr 89338 s)) (by
    intro ⟨_, h⟩; rw [h] at p3; exact absurd p3.1 (by decide))
  rw [show (89340 : Nat) = 89338 + 1 + 1 from rfl, td_dots_add, td_dots_add]
  simp only [td_dots_one]
  refine ⟨by rw [r3.1, r2.1, r1.1, h0], r3.2.1, ?_, ?_⟩
  · rw [r3.2.2.1, r2.2.2.1, r1.2.2.1]
  · rw [l3, l2]; unfold State.rendering; rw [r1.2.2.2]

/-! ### T-PPU-1 on the dot -/

/-- T-PPU-1 on `Nes.Ppu.dot`: an even frame, or a frame with rendering disabled, is 89342 dots. -/
theorem T_PPU_1_frame_dots_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 0) (h : s.frameOdd = false ∨ s.rendering = false) :
    (dots rd pr 89342 s).dot = 0 ∧ (dots rd pr 89342 s).scanline = 0 ∧
      (dots rd pr 89342 s).frameOdd = !s.frameOdd := by
  have r := td_to_339 rd pr s hd hl
  have r4 := td_dot_step rd pr _ r.2.1 (by omega) (by
    intro ⟨_, ho, hr⟩
    rw [r.2.2.1] at ho; rw [r.2.2.2] at hr
    rcases h with h | h <;> simp_all)
  have w := advance_wrap _ r4.2.1 (by omega)
  rw [← td_lin_dot rd pr, ← td_valid_dot rd pr, ← (td_dot_pos rd pr _).2.2.1] at w
  obtain ⟨a, b⟩ := pos_of_lin0 _ w.2.1 w.1
  rw [show (89342 : Nat) = 89340 + 1 + 1 from rfl, td_dots_add, td_dots_add]
  simp only [td_dots_one]
  exact ⟨a, b, by rw [w.2.2, r4.2.2.1, r.2.2.1]⟩

/-- T-PPU-1 on `Nes.Ppu.dot`: an odd frame with rendering enabled is 89341 dots. -/
theorem T_PPU_1_odd_frame_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 0) (ho : s.frameOdd = true) (hr : s.rendering = true) :
    (dots rd pr 89341 s).dot = 0 ∧ (dots rd pr 89341 s).scanline = 0 ∧
      (dots rd pr 89341 s).frameOdd = false := by
  have r := td_to_339 rd pr s hd hl
  have w := advance_skip _ r.2.1 r.1 (by rw [r.2.2.1, ho]) (by rw [r.2.2.2, hr])
  rw [← td_lin_dot rd pr, ← td_valid_dot rd pr, ← (td_dot_pos rd pr _).2.2.1] at w
  obtain ⟨a, b⟩ := pos_of_lin0 _ w.2.1 w.1
  rw [show (89341 : Nat) = 89340 + 1 from rfl, td_dots_add]
  simp only [td_dots_one]
  exact ⟨a, b, by rw [w.2.2, r.2.2.1, ho]; rfl⟩

/-! ### The flags at `(241, 1)` and `(261, 1)` -/

/-- The dot from `(l, 0)`: its rendering half sits at `(l, 1)` and keeps the flags. -/
private theorem td_from0 (rd pr) (s : State) (hd : s.dot = 0) :
    (render rd pr s.advance).dot = 1 ∧ (render rd pr s.advance).scanline = s.scanline ∧
    (render rd pr s.advance).suppressVbl = s.suppressVbl ∧
    (render rd pr s.advance).ctrl = s.ctrl ∧ (render rd pr s.advance).nmiOut = s.nmiOut := by
  have k := td_keep_render rd pr s.advance
  have ar := advance_regs s
  have had : s.advance.dot = 1 ∧ s.advance.scanline = s.scanline := by
    unfold advance
    simp [hd]
  exact ⟨k.dot.trans had.1, k.scanline.trans had.2, k.suppressVbl.trans ar.2.2.1,
    k.ctrl.trans ar.2.2.2.2, k.nmiOut.trans ar.2.1⟩

/-- T-PPU-1 on `Nes.Ppu.dot`: the dot from `(241, 0)` reaches `(241, 1)` and, unless a status
read armed the suppression, sets vblank and frame-ready and drives the NMI line from `ctrl.7`. -/
theorem T_PPU_1_vblank_set_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 241) (hs : s.suppressVbl = false) :
    (Nes.Ppu.dot rd pr s).scanline = 241 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
    (Nes.Ppu.dot rd pr s).vblank = true ∧ (Nes.Ppu.dot rd pr s).frameReady = true ∧
    (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable := by
  have r := td_from0 rd pr s hd
  have f := td_dot_fields rd pr s
  generalize render rd pr s.advance = u at r f
  rw [hl, hs] at r
  obtain ⟨r1, r2, r3, r4, -⟩ := r
  unfold State.vblank State.nmiLine State.nmiEnable
  rw [f.1, f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2]
  simp [dotEvents, State.nmiEnable, r1, r2, r3, r4, u8_or80]

/-- T-PPU-1 on `Nes.Ppu.dot`: the dot from `(261, 0)` reaches `(261, 1)` and clears vblank,
sprite-0 hit, sprite overflow and the NMI line. -/
theorem T_PPU_1_vblank_clear_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 261) :
    (Nes.Ppu.dot rd pr s).scanline = 261 ∧ (Nes.Ppu.dot rd pr s).dot = 1 ∧
    (Nes.Ppu.dot rd pr s).vblank = false ∧ (Nes.Ppu.dot rd pr s).spr0Hit = false ∧
    (Nes.Ppu.dot rd pr s).sprOverflow = false ∧ (Nes.Ppu.dot rd pr s).nmiLine = false := by
  have r := td_from0 rd pr s hd
  have f := td_dot_fields rd pr s
  generalize render rd pr s.advance = u at r f
  rw [hl] at r
  obtain ⟨r1, r2, -, -, -⟩ := r
  unfold State.vblank State.nmiLine State.spr0Hit State.sprOverflow
  rw [f.1, f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1]
  simp [dotEvents, r1, r2, u8_and1F_80, u8_and1F_40, u8_and1F_20]

/-- T-PPU-5 on `Nes.Ppu.dot`: at vblank start the NMI line follows `ctrl.7`. -/
theorem T_PPU_5_nmi_at_vblank_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 241) (hs : s.suppressVbl = false) :
    (Nes.Ppu.dot rd pr s).nmiLine = s.nmiEnable ∧ (Nes.Ppu.dot rd pr s).vblank = true :=
  have h := T_PPU_1_vblank_set_dot rd pr s hd hl hs
  ⟨h.2.2.2.2, h.2.2.1⟩

/-! ### Suppression -/

/-- A dot from a position on lines 241–261 (before the skip point) keeps "vblank clear ∧ NMI line
low", if the suppression is armed when it lands on `(241, 1)`. -/
private theorem td_dot_noVbl (rd pr) (s : State) (hv : Valid s) (hlo : 241 * 341 ≤ lin s)
    (hhi : lin s + 1 ≤ 89340) (hsup : lin s = 241 * 341 → s.suppressVbl = true)
    (h₁ : s.vblank = false) (h₂ : s.nmiOut = false) :
    (Nes.Ppu.dot rd pr s).vblank = false ∧ (Nes.Ppu.dot rd pr s).nmiOut = false := by
  have a := advance_step s hv (by omega) (by omega)
  have ar := advance_regs s
  have hsl : 240 ≤ s.advance.scanline.toNat := by
    have := a.2.1; unfold Valid lin at *; omega
  have k := td_keep_render rd pr s.advance
  have hst := td_status_render rd pr s.advance hsl
  have f := td_dot_fields rd pr s
  unfold State.vblank at *
  rw [f.2.2.2.2.1, f.2.2.2.2.2.1]
  generalize hu : render rd pr s.advance = u at k hst
  have hus : u.status = s.status := hst.trans ar.1
  have hun : u.nmiOut = s.nmiOut := k.nmiOut.trans ar.2.1
  unfold dotEvents
  split
  · rename_i hd
    split
    · rename_i hsl'
      have hd' : s.advance.dot = 1 := by rw [← k.dot]; simpa using hd
      have hl' : s.advance.scanline = 241 := by rw [← k.scanline]; simpa using hsl'
      have hlin : lin s = 241 * 341 := by
        have := a.1; unfold lin at this ⊢; rw [hd', hl'] at this; simp at this; omega
      have hsv : u.suppressVbl = true := by rw [k.suppressVbl, ar.2.2.1]; exact hsup hlin
      simp only [hsv, ↓reduceIte]
      rw [hus, hun]; exact ⟨h₁, h₂⟩
    · split
      · simp [u8_and1F_80]
      · rw [hus, hun]; exact ⟨h₁, h₂⟩
  · rw [hus, hun]; exact ⟨h₁, h₂⟩

private theorem td_dots_noVbl (rd pr) (k : Nat) (s : State) (hv : Valid s)
    (hlo : 241 * 341 ≤ lin s) (hhi : lin s + k ≤ 89340)
    (hsup : lin s = 241 * 341 → s.suppressVbl = true)
    (h₁ : s.vblank = false) (h₂ : s.nmiOut = false) :
    (dots rd pr k s).vblank = false ∧ (dots rd pr k s).nmiOut = false := by
  induction k generalizing s with
  | zero => exact ⟨h₁, h₂⟩
  | succ k ih =>
    have hs := td_dot_step rd pr s hv (by omega) (by omega)
    have := td_dot_noVbl rd pr s hv hlo (by omega) hsup h₁ h₂
    rw [td_dots_succ]
    exact ih _ hs.2.1 (by omega) (by omega) (by omega) this.1 this.2

/-- T-PPU-5 on `Nes.Ppu.dot`: a `$2002` read one dot before vblank (state at `(241, 0)`)
suppresses that frame's vblank flag and NMI, through the flag clear at `(261, 1)`. -/
theorem T_PPU_5_suppress_dot (rd : UInt16 → UInt8) (pr : UInt8 → UInt8) (s : State)
    (hd : s.dot = 0) (hl : s.scanline = 241) :
    ∀ k, k ≤ 6821 →
      (dots rd pr k (s.readStatus).1).vblank = false ∧
      (dots rd pr k (s.readStatus).1).nmiLine = false := by
  intro k hk
  have hr1 : (s.readStatus).1.vblank = false := by
    simp [State.readStatus, State.vblank, u8_and7F_80]
  have hr2 : (s.readStatus).1.nmiOut = false := by simp [State.readStatus]
  have hr3 : (s.readStatus).1.suppressVbl = true := by simp [State.readStatus, hd, hl]
  have hrd : (s.readStatus).1.dot = 0 := by simp [State.readStatus, hd]
  have hrl : (s.readStatus).1.scanline = 241 := by simp [State.readStatus, hl]
  have hrv : Valid (s.readStatus).1 := by unfold Valid; simp [hrd, hrl]
  have h0 : lin (s.readStatus).1 = 241 * 341 := by unfold lin; simp [hrd, hrl]
  exact td_dots_noVbl rd pr k _ hrv (by omega) (by omega) (fun _ => hr3) hr1 hr2

/-! ### Enabling the interrupt -/

/-- T-PPU-5: a `$2000` write sets the NMI line to exactly "bit 7 of the value ∧ vblank". -/
theorem T_PPU_5_enable_exact (s : State) (d : UInt8) :
    (s.cpuWrite 0x2000 d).1.nmiLine = ((d &&& 0x80 != 0) && s.vblank) := by
  have : ((0x2000 : UInt16) &&& 7).toNat = 0 := by decide
  simp only [State.cpuWrite, this, State.writeCtrl, State.nmiLine, State.vblank]

end Nes.Ppu.Proofs
