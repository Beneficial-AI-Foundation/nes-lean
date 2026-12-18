import PROOF.NesProofs.Ppu.Data
import PROOF.NesProofs.Ppu.DataBus
import PROOF.NesProofs.Ppu.Sprite0
import PROOF.NesProofs.Ppu.Sprites
import PROOF.NesProofs.Ppu.StaticFrameSpr
import PROOF.NesProofs.Ppu.Timing
import PROOF.NesProofs.Ppu.TimingDot
import PROOF.NesProofs.Ppu.Vblank
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.Specs.SecondaryInterruptWiring
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Picture

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem frames_have_console_timing : NesSpec.frames_have_console_timing := by
  unfold NesSpec.frames_have_console_timing
  exact ⟨@Nes.Ppu.Proofs.T_PPU_1_frame_dots,
    @Nes.Ppu.Proofs.T_PPU_1_odd_frame,
    @Nes.Ppu.Proofs.T_PPU_1_cpu_cycles,
    @Nes.Ppu.Proofs.T_PPU_1_frame_rate,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_set,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_clear,
    @Nes.Ppu.Proofs.T_PPU_1_frame_dots_dot,
    @Nes.Ppu.Proofs.T_PPU_1_odd_frame_dot,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_set_dot,
    @Nes.Ppu.Proofs.T_PPU_1_vblank_clear_dot⟩

theorem video_memory_reads_behave_as_on_chip : NesSpec.video_memory_reads_behave_as_on_chip := by
  unfold NesSpec.video_memory_reads_behave_as_on_chip
  exact ⟨@Nes.Ppu.Proofs.T_PPU_7_buffered,
    @Nes.Ppu.Proofs.T_PPU_7_palette,
    @Nes.Ppu.Proofs.T_PPU_7_increment,
    @Nes.Ppu.Proofs.T_PPU_7_two_reads,
    @Nes.Ppu.Proofs.T_PPU_7_settled,
    @Nes.Ppu.Proofs.T_PPU_7_back_to_back,
    @Nes.System.Proofs.DataBus.nes_cpuRead_2007,
    T_SYS_4_step_cpu, runFrame_steps⟩

theorem frame_end_interrupt_fires_as_on_chip : NesSpec.frame_end_interrupt_fires_as_on_chip := by
  unfold NesSpec.frame_end_interrupt_fires_as_on_chip
  exact ⟨@Nes.Ppu.Proofs.T_PPU_5_nmi_at_vblank,
    @Nes.Ppu.Proofs.T_PPU_5_toggle,
    @Nes.Ppu.Proofs.T_PPU_5_retrigger_cpuWrite,
    @Nes.Ppu.Proofs.T_PPU_5_suppress,
    @Nes.Ppu.Proofs.T_PPU_5_nmi_at_vblank_dot,
    @Nes.Ppu.Proofs.T_PPU_5_suppress_dot,
    @Nes.Ppu.Proofs.T_PPU_5_enable_exact⟩

theorem sprite_search_picks_first_eight_on_line : NesSpec.sprite_search_picks_first_eight_on_line := by
  unfold NesSpec.sprite_search_picks_first_eight_on_line
  exact ⟨@Nes.Ppu.Proofs.T_PPU_3_eval,
    @Nes.Ppu.Proofs.T_PPU_4_clear,
    @Nes.Ppu.Proofs.T_PPU_3_ppuDot⟩

end NesProofs
