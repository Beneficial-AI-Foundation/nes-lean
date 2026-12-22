import CODE.Nes.System.Nes
import PROOF.NesProofs.Bus.Mirroring

/-!
# `Nes.System.Proofs.MirroringBus` — T-BUS-1 on the console's buses

`Nes.Bus.Proofs.Mirroring` proves the mirroring laws on the address decoders `decode` and
`ppuDecode`. This file states them on the functions that the console's clock step calls:
the processor bus `Nes.cpuRead` / `Nes.cpuWrite` and the picture chip's bus `Nes.ppuPeek` /
`Nes.ppuPoke` / `Nes.palPeek`.

* `T_BUS_1_ram_bus`: on `$0000–$1FFF` a read returns, and a write sets, work-RAM cell
  `a mod $800`, and a read changes nothing.
* `T_BUS_1_ppuReg_bus`: on `$2000–$3FFF` a read or write of `a` is the same as one of
  `$2000 + a mod 8`.
* `T_BUS_1_ppuReg_select`: on `$2000–$3FFF` a read is the picture chip's register read, and
  the picture chip's register read and write select the register by `a mod 8`.
* `T_BUS_1_ppu_bus_wrap`: the picture chip's bus reads and writes `a + $4000` as `a`.
* `T_BUS_1_nametable_bus`: on `$2000–$3EFF` a picture-bus read returns, and a write sets, the
  video-memory cell `ciramIndex (cartridge mirroring) a`.
* `T_BUS_1_palette_index`, `T_BUS_1_palette_bus`: the palette cell of `a` is `a mod 32`, except
  that `$10/$14/$18/$1C` share `$00/$04/$08/$0C`; palette writes and reads use that cell.
* `T_BUS_1_fourScreen_as_vertical`: four-screen mirroring selects the same video-memory cell as
  vertical mirroring (the emulator does not model the extra cartridge memory).

Method: unfold the bus function, decide its range tests from the hypotheses (`toNat` and
`omega`), and rewrite the address masks with the `toNat` lemmas of `Bus.Mirroring`.
-/

namespace Nes.System.Proofs.MirroringBus

open Nes.System Nes.Bus Nes.Bus.Proofs

private theorem mb_not_lt_2000 (a : UInt16) (h : 0x2000 ≤ a) : ¬ a < 0x2000 := by
  rw [UInt16.le_iff_toNat_le] at h; rw [UInt16.lt_iff_toNat_lt]; simp at h ⊢; omega

private theorem mb_mask_3FFF (a : UInt16) (h : a < 0x4000) : a &&& 0x3FFF = a := by
  rw [UInt16.lt_iff_toNat_lt] at h; apply UInt16.toNat_inj.mp; simp at h ⊢; omega

/-- A register read in `$2000–$3FFF` is the picture chip's register read. -/
private theorem mb_cpuRead_reg (n : Nes) (a : UInt16) (h1 : 0x2000 ≤ a) (h2 : a < 0x4000) :
    n.cpuRead a =
      (let rd := Ppu.State.read2007At n.clkCpu
          (fun a => Nes.ppuPeek n.cart n.ciram n.ciram_size a)
          (fun i => Nes.palPeek n.pal n.pal_size i)
        let (ppu, v) := n.ppu.cpuRead rd a
        ({ n with ppu }, v)) := by
  have hn := mb_not_lt_2000 a h1
  simp only [Nes.cpuRead, hn, h2, ↓reduceIte]

private theorem mb_ppu_cpuRead_mask (rd : Ppu.State → Ppu.State × UInt8) (s : Ppu.State)
    (a b : UInt16) (h : a &&& 7 = b &&& 7) : s.cpuRead rd a = s.cpuRead rd b := by
  unfold Ppu.State.cpuRead; rw [h]

private theorem mb_ppu_cpuWrite_mask (s : Ppu.State) (a b : UInt16) (d : UInt8)
    (h : a &&& 7 = b &&& 7) : s.cpuWrite a d = s.cpuWrite b d := by
  unfold Ppu.State.cpuWrite; rw [h]

theorem T_BUS_1_ram_bus :
    (∀ (a : UInt16), (ramIndex a).val = a.toNat % 2048) ∧
    ∀ (n : Nes) (a : UInt16), a < 0x2000 →
      (n.cpuRead a).1 = n ∧
      (n.cpuRead a).2 = n.ram[(ramIndex a).val]'(fin_lt_size n.ram_size _) ∧
      ∀ v, (n.cpuWrite a v).ram = n.ram.set (ramIndex a).val v (fin_lt_size n.ram_size _) := by
  refine ⟨fun a => ramOffset_toNat a, fun n a h => ?_⟩
  simp only [Nes.cpuRead, Nes.cpuWrite, h, ↓reduceIte, and_self, implies_true]

theorem T_BUS_1_ppuReg_bus :
    ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
      n.cpuRead a = n.cpuRead (0x2000 + a % 8) ∧
      ∀ v, n.cpuWrite a v = n.cpuWrite (0x2000 + a % 8) v := by
  intro n a h1 h2
  have h2' := h2
  rw [UInt16.lt_iff_toNat_lt] at h2'; simp at h2'
  have e : (0x2000 + a % 8).toNat = 0x2000 + a.toNat % 8 := by
    rw [UInt16.toNat_add, UInt16.toNat_mod]; simp; omega
  have b1 : (0x2000 : UInt16) ≤ 0x2000 + a % 8 := by rw [UInt16.le_iff_toNat_le, e]; simp
  have b2 : 0x2000 + a % 8 < (0x4000 : UInt16) := by
    rw [UInt16.lt_iff_toNat_lt, e]; simp; omega
  have hm : a &&& 7 = (0x2000 + a % 8) &&& 7 := by
    apply UInt16.toNat_inj.mp; simp only [toNat_and_7, e]; omega
  refine ⟨?_, fun v => ?_⟩
  · have hr : ∀ rd (s : Ppu.State), s.cpuRead rd a = s.cpuRead rd (0x2000 + a % 8) :=
      fun rd s => mb_ppu_cpuRead_mask rd s a _ hm
    rw [mb_cpuRead_reg n a h1 h2, mb_cpuRead_reg n _ b1 b2]; simp only [hr]
  · have hn := mb_not_lt_2000 a h1
    have hn' := mb_not_lt_2000 _ b1
    simp only [Nes.cpuWrite, hn, h2, hn', b2, ↓reduceIte, mb_ppu_cpuWrite_mask _ a _ v hm]

theorem T_BUS_1_ppuReg_select :
    (∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x4000 →
      n.cpuRead a =
        (let rd := Ppu.State.read2007At n.clkCpu
            (fun a => Nes.ppuPeek n.cart n.ciram n.ciram_size a)
            (fun i => Nes.palPeek n.pal n.pal_size i)
          let (ppu, v) := n.ppu.cpuRead rd a
          ({ n with ppu }, v))) ∧
    (∀ (rd : Ppu.State → Ppu.State × UInt8) (s : Ppu.State) (a : UInt16),
      s.cpuRead rd a = match a.toNat % 8 with
        | 2 => s.readStatus
        | 4 => s.readOamData
        | 7 => rd s
        | _ => (s, s.ioLatch)) ∧
    (∀ (s : Ppu.State) (a : UInt16) (d : UInt8),
      s.cpuWrite a d =
        (let s := { s with ioLatch := d }
         match a.toNat % 8 with
         | 0 => (s.writeCtrl d, none)
         | 1 => (s.writeMask d, none)
         | 3 => (s.writeOamAddr d, none)
         | 4 => (s.writeOamData d, none)
         | 5 => (s.writeScroll d, none)
         | 6 => (s.writeAddr d, none)
         | 7 => let (s, wr) := s.writeData d; (s, some wr)
         | _ => (s, none))) := by
  refine ⟨mb_cpuRead_reg, fun rd s a => ?_, fun s a d => ?_⟩
  · unfold Ppu.State.cpuRead; rw [toNat_and_7]; rfl
  · unfold Ppu.State.cpuWrite; rw [toNat_and_7]; rfl

theorem T_BUS_1_ppu_bus_wrap :
    ∀ (n : Nes) (a : UInt16),
      Nes.ppuPeek n.cart n.ciram n.ciram_size (a + 0x4000) =
        Nes.ppuPeek n.cart n.ciram n.ciram_size a ∧
      ∀ v, n.ppuPoke (a + 0x4000) v = n.ppuPoke a v := by
  intro n a
  have h : (a + 0x4000) &&& 0x3FFF = a &&& 0x3FFF := by
    apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]
  exact ⟨by simp only [Nes.ppuPeek, h], fun v => by simp only [Nes.ppuPoke, h]⟩

theorem T_BUS_1_nametable_bus :
    ∀ (n : Nes) (a : UInt16), 0x2000 ≤ a → a < 0x3F00 →
      Nes.ppuPeek n.cart n.ciram n.ciram_size a =
        n.ciram[(ciramIndex n.cart.mirroring a).val]'(fin_lt_size n.ciram_size _) ∧
      ∀ v, (n.ppuPoke a v).ciram =
        n.ciram.set (ciramIndex n.cart.mirroring a).val v (fin_lt_size n.ciram_size _) := by
  intro n a h1 h2
  have hn := mb_not_lt_2000 a h1
  have e := mb_mask_3FFF a (by
    rw [UInt16.lt_iff_toNat_lt] at h2 ⊢; simp at h2 ⊢; omega)
  exact ⟨by simp only [Nes.ppuPeek, e, hn, ↓reduceIte],
    fun v => by simp only [Nes.ppuPoke, e, hn, h2, ↓reduceIte]⟩

theorem T_BUS_1_palette_index :
    ∀ (a : UInt16), (paletteIndex a).val =
      if a.toNat % 4 = 0 ∧ 16 ≤ a.toNat % 32 then a.toNat % 32 - 16 else a.toNat % 32 := by
  intro a
  simp only [paletteIndex]
  have i1 : (a &&& 0x1F &&& 0x3).toNat = a.toNat % 4 := by simp
  by_cases c : a.toNat % 4 = 0 ∧ 16 ≤ a.toNat % 32
  · have hc : ((a &&& 0x1F &&& 0x3 == 0) && (0x10 ≤ a &&& 0x1F)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt16.toNat_inj,
        UInt16.le_iff_toNat_le, i1]; simp; omega
    simp only [hc, c, ↓reduceDIte, ↓reduceIte, and_self]
    rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le]; simp; omega)]; simp
  · have hc : ¬ ((a &&& 0x1F &&& 0x3 == 0) && (0x10 ≤ a &&& 0x1F)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt16.toNat_inj,
        UInt16.le_iff_toNat_le, i1]; simp; omega
    simp only [hc, c, ↓reduceIte]; simp

theorem T_BUS_1_palette_bus :
    (∀ (n : Nes) (a : UInt16) (v : UInt8), 0x3F00 ≤ a → a < 0x4000 →
      (n.ppuPoke a v).pal =
        n.pal.set (paletteIndex a).val (v &&& 0x3F) (fin_lt_size n.pal_size _)) ∧
    (∀ (pal : ByteArray) (h : pal.size = 32) (i : UInt8),
      Nes.palPeek pal h i = pal[(paletteIndex i.toUInt16).val]'(fin_lt_size h _)) := by
  refine ⟨fun n a v h1 h2 => ?_, fun _ _ _ => rfl⟩
  have h1' := h1
  rw [UInt16.le_iff_toNat_le] at h1'; simp at h1'
  have hn : ¬ a < 0x2000 := by rw [UInt16.lt_iff_toNat_lt]; simp; omega
  have hn2 : ¬ a < 0x3F00 := by rw [UInt16.lt_iff_toNat_lt]; simp; omega
  simp only [Nes.ppuPoke, mb_mask_3FFF a h2, hn, hn2, ↓reduceIte]

theorem T_BUS_1_fourScreen_as_vertical :
    ∀ (a : UInt16), ciramIndex .fourScreen a = ciramIndex .vertical a :=
  fun _ => rfl

end Nes.System.Proofs.MirroringBus
