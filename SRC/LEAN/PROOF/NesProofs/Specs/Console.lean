import CODE.Nes.System.Nes
import PROOF.NesProofs.Bus.Mirroring
import PROOF.NesProofs.Input.Controller
import PROOF.NesProofs.System.Clock
import PROOF.NesProofs.System.Determinism
import PROOF.NesProofs.System.Dma
import PROOF.NesProofs.System.Interrupts
import PROOF.NesProofs.System.SaveState
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Console

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem clocks_and_frames : NesSpec.clocks_and_frames := by
  unfold NesSpec.clocks_and_frames
  exact ⟨@Nes.System.Proofs.T_SYS_1_clock,
    @Nes.System.Proofs.T_SYS_1_powerOn,
    @Nes.System.Proofs.T_SYS_3_frames,
    @Nes.System.Nes.runFrameAudio_fst⟩

theorem save_states : NesSpec.save_states := by
  unfold NesSpec.save_states
  exact ⟨@Nes.System.Proofs.SaveState.T_REF_3_roundtrip,
    @Nes.System.Proofs.SaveState.T_REF_3_injective⟩

theorem replay : NesSpec.replay := by
  unfold NesSpec.replay
  exact ⟨@Nes.System.Proofs.Determinism.T_REF_4_prefix,
    @Nes.System.Proofs.Determinism.T_REF_4_split,
    @Nes.System.Proofs.Determinism.T_REF_4_script_state,
    @Nes.System.Proofs.Determinism.T_REF_4_hashes,
    @Nes.System.Proofs.Determinism.T_REF_4_replay⟩

theorem sprite_memory_copy : NesSpec.sprite_memory_copy :=
  @Nes.System.Proofs.T_SYS_2_oam_dma

theorem interrupt_wiring : NesSpec.interrupt_wiring := by
  unfold NesSpec.interrupt_wiring
  exact ⟨@Nes.System.Proofs.T_SYS_4_apuIrq,
    @Nes.System.Proofs.T_SYS_4_irq_wiring,
    @Nes.System.Proofs.T_SYS_4_dots,
    @Nes.System.Proofs.T_SYS_4_cpu_projection,
    @Nes.System.Proofs.T_SYS_4_nmi⟩

theorem controllers : NesSpec.controllers := by
  unfold NesSpec.controllers
  exact ⟨@Nes.Input.Proofs.controller_reads_in_order,
    @Nes.Input.Proofs.controller_after_8,
    @Nes.Input.Proofs.controller_strobe_high⟩

theorem mirrored_addresses : NesSpec.mirrored_addresses := by
  unfold NesSpec.mirrored_addresses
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
    @Nes.Bus.Proofs.T_BUS_1_ciram_singleHigh⟩

end NesProofs
