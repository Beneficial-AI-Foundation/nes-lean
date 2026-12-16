import PROOF.NesProofs.Ppu.Data
import PROOF.NesProofs.Ppu.Sprite0
import PROOF.NesProofs.Ppu.Sprites
import PROOF.NesProofs.Ppu.Timing
import PROOF.NesProofs.Ppu.Vblank
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Picture

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem frame_timing : NesSpec.frame_timing := by
  unfold NesSpec.frame_timing
  exact ⟨@Nes.Ppu.Proofs.T_PPU_1_frame_dots,
    @Nes.Ppu.Proofs.T_PPU_1_odd_frame,
    @Nes.Ppu.Proofs.T_PPU_1_cpu_cycles,
    @Nes.Ppu.Proofs.T_PPU_1_frame_rate,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_set,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_clear⟩

theorem video_memory_reads : NesSpec.video_memory_reads := by
  unfold NesSpec.video_memory_reads
  exact ⟨@Nes.Ppu.Proofs.T_PPU_7_buffered,
    @Nes.Ppu.Proofs.T_PPU_7_palette,
    @Nes.Ppu.Proofs.T_PPU_7_increment,
    @Nes.Ppu.Proofs.T_PPU_7_two_reads,
    @Nes.Ppu.Proofs.T_PPU_7_settled,
    @Nes.Ppu.Proofs.T_PPU_7_back_to_back⟩

theorem frame_end_interrupt : NesSpec.frame_end_interrupt := by
  unfold NesSpec.frame_end_interrupt
  exact ⟨@Nes.Ppu.Proofs.T_PPU_5_nmi_at_vblank,
    @Nes.Ppu.Proofs.T_PPU_5_toggle,
    @Nes.Ppu.Proofs.T_PPU_5_retrigger_cpuWrite,
    @Nes.Ppu.Proofs.T_PPU_5_suppress⟩

theorem sprite_selection : NesSpec.sprite_selection := by
  unfold NesSpec.sprite_selection
  exact ⟨@Nes.Ppu.Proofs.T_PPU_3_eval,
    @Nes.Ppu.Proofs.T_PPU_4_clear⟩

end NesProofs
