import CODE.Nes.Cart.Mapper
import PROOF.NesProofs.Cart.Ines

/-! # Loading a serialized header and its program and graphics data -/

namespace Nes.Cart

/-- Once all sixteen header bytes are present, appending data leaves the parse unchanged. -/
private theorem parse_append (b data : ByteArray) (hb : 16 ≤ b.size) :
    parse (b ++ data) = parse b := by
  have h : 16 ≤ (b ++ data).size := by rw [ByteArray.size_append]; omega
  simp (disch := omega) only [parse, dite_eq_left h, dite_eq_left hb, ByteArray.getElem_append_left]

/-- With no trainer, the two slices selected by the header recover both inputs exactly. -/
private theorem load_rom (h : Header) (prg chr : ByteArray) (wf : h.WF)
    (ht : h.trainer = false) (hp : prg.size = h.prgRomSize) (pos : 0 < prg.size)
    (hc : chr.size = h.chrRomSize) :
    Rom.load (serialize h ++ prg ++ chr) = .ok ⟨h, prg, chr, pos⟩ := by
  have parse_ok : parse (serialize h ++ prg ++ chr) = some h := by
    rw [ByteArray.append_assoc, parse_append _ _ (Nat.le_refl _), parse_serialize h wf]
  have prg_ok : (serialize h ++ prg ++ chr).extract 16 (16 + prg.size) = prg := by
    rw [← serialize_size h, ← ByteArray.size_append, ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append
  have chr_ok : (serialize h ++ prg ++ chr).extract (16 + prg.size)
      (16 + prg.size + chr.size) = chr := by
    rw [← serialize_size h, ← ByteArray.size_append]
    exact ByteArray.extract_append_eq_right rfl rfl
  simp only [Rom.load, parse_ok, ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    ← hp, ← hc, ByteArray.size_append, serialize_size, Nat.lt_irrefl, prg_ok, chr_ok, dite_eq_left pos]

private theorem supported_mapper (h : Header) (hm : h.mapper ∈ [0, 1, 2, 3, 4, 7]) :
    ∃ m, MapperState.ofHeader h = .ok m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold MapperState.ofHeader
  rcases hm with e | e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩

/-- The cartridge loader accepts a supported, trainer-free iNES 1.0 file and retains its data. -/
theorem valid_files_load (h : Header) (prg chr : ByteArray) (wf : h.WF)
    (ht : h.trainer = false) (_hn : h.nes2 = false) (hp : prg.size = h.prgRomSize)
    (pos : 0 < prg.size) (hc : chr.size = h.chrRomSize) (hm : h.mapper ∈ [0, 1, 2, 3, 4, 7]) :
    ∃ c : Cart, Cart.load (serialize h ++ prg ++ chr) = .ok c ∧ c.rom.prg = prg ∧ c.rom.chr = chr := by
  obtain ⟨m, em⟩ := supported_mapper h hm
  refine ⟨⟨⟨h, prg, chr, pos⟩, CartState.init m⟩, ?_, rfl, rfl⟩
  rw [Cart.load, load_rom h prg chr wf ht hp pos hc]
  change (do let mapper ← MapperState.ofHeader h
             return Cart.mk ⟨h, prg, chr, pos⟩ (CartState.init mapper)) = _
  rw [em]
  rfl

end Nes.Cart
