import CODE.Nes.System.Nes
import PROOF.NesProofs.Bus.Mirroring
import PROOF.NesProofs.Bus.MirroringBus
import PROOF.NesProofs.Input.Controller
import PROOF.NesProofs.Input.ControllerBus
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.Specs.SecondaryInterruptWiring
import PROOF.NesProofs.System.Clock
import PROOF.NesProofs.System.ClockDots
import PROOF.NesProofs.System.Determinism
import PROOF.NesProofs.System.Dma
import PROOF.NesProofs.System.DmaPause
import PROOF.NesProofs.System.Interrupts
import PROOF.NesProofs.System.SaveState
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Console

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem clocks_stay_in_step_and_count_frames : NesSpec.clocks_stay_in_step_and_count_frames := by
  unfold NesSpec.clocks_stay_in_step_and_count_frames
  exact ⟨@Nes.System.Proofs.T_SYS_1_clock,
    @Nes.System.Proofs.T_SYS_1_powerOn,
    @Nes.System.Proofs.T_SYS_3_frames,
    @Nes.System.Nes.runFrameAudio_fst,
    @Nes.System.Proofs.T_SYS_1_dots,
    runFrame_steps⟩

theorem save_then_load_restores_state : NesSpec.save_then_load_restores_state := by
  unfold NesSpec.save_then_load_restores_state
  exact ⟨@Nes.System.Proofs.SaveState.T_REF_3_roundtrip,
    @Nes.System.Proofs.SaveState.T_REF_3_injective⟩

theorem runs_are_determined_by_inputs : NesSpec.runs_are_determined_by_inputs := by
  unfold NesSpec.runs_are_determined_by_inputs
  exact ⟨@Nes.System.Proofs.Determinism.T_REF_4_prefix,
    @Nes.System.Proofs.Determinism.T_REF_4_split,
    @Nes.System.Proofs.Determinism.T_REF_4_hashes,
    @Nes.System.Proofs.Determinism.T_REF_4_inputs_applied,
    @Nes.System.Proofs.Determinism.runScript_eq_runFrames⟩

theorem sprite_copy_finishes_in_513_or_514_cycles : NesSpec.sprite_copy_finishes_in_513_or_514_cycles := by
  unfold NesSpec.sprite_copy_finishes_in_513_or_514_cycles
  exact ⟨@Nes.System.Proofs.T_SYS_2_oam_dma,
    @Nes.System.Proofs.DmaPause.oam_dma_dmc_idle_ram,
    runFrame_steps⟩

theorem interrupt_lines_wired_as_on_console : NesSpec.interrupt_lines_wired_as_on_console := by
  unfold NesSpec.interrupt_lines_wired_as_on_console
  exact ⟨@Nes.System.Proofs.T_SYS_4_apuIrq,
    @Nes.System.Proofs.T_SYS_4_irq_wiring,
    @Nes.System.Proofs.T_SYS_4_dots,
    T_SYS_4_cpu_projection,
    @Nes.System.Proofs.T_SYS_4_nmi⟩

theorem controller_reads_return_buttons_in_order : NesSpec.controller_reads_return_buttons_in_order := by
  unfold NesSpec.controller_reads_return_buttons_in_order
  exact ⟨@Nes.Input.Proofs.controller_reads_in_order,
    @Nes.Input.Proofs.controller_after_8,
    @Nes.Input.Proofs.controller_strobe_high,
    @Nes.System.Proofs.ControllerBus.controllers_bus,
    @Nes.System.Proofs.ControllerBus.controllers_step,
    @Nes.System.Proofs.ControllerBus.controllers_step_write,
    @Nes.System.Proofs.ControllerBus.controller_writes_idle,
    @Nes.System.Proofs.ControllerBus.controller_writes_release,
    runFrame_steps⟩

theorem memory_map_mirrors_as_on_console : NesSpec.memory_map_mirrors_as_on_console := by
  unfold NesSpec.memory_map_mirrors_as_on_console
  exact ⟨@Nes.Bus.Proofs.T_BUS_1_ram,
    @Nes.Bus.Proofs.T_BUS_1_ppuReg,
    @Nes.Bus.Proofs.T_BUS_1_ppu_wrap,
    @Nes.Bus.Proofs.T_BUS_1_palette,
    @Nes.Bus.Proofs.T_BUS_1_palette_aliases,
    @Nes.Bus.Proofs.T_BUS_1_palette_period,
    @Nes.Bus.Proofs.T_BUS_1_nametable_fold,
    @Nes.Bus.Proofs.T_BUS_1_nametable_idem,
    @Nes.Bus.Proofs.T_BUS_1_nametable,
    @Nes.Bus.Proofs.T_BUS_1_ciram_horizontal,
    @Nes.Bus.Proofs.T_BUS_1_ciram_vertical,
    @Nes.Bus.Proofs.T_BUS_1_ciram_singleLow,
    @Nes.Bus.Proofs.T_BUS_1_ciram_singleHigh,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_ram_bus,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_ppuReg_bus,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_ppuReg_select,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_ppu_bus_wrap,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_nametable_bus,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_palette_index,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_palette_bus,
    @Nes.System.Proofs.MirroringBus.T_BUS_1_fourScreen_as_vertical⟩

end NesProofs
