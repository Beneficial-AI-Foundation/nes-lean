import PROOF.NesProofs.Apu.Dmc
import PROOF.NesProofs.Apu.FrameCounter
import PROOF.NesProofs.Apu.FrameCounterBus
import PROOF.NesProofs.Apu.Mixer
import PROOF.NesProofs.Apu.MixSample
import PROOF.NesProofs.Apu.MixSampleOrder
import PROOF.NesProofs.Apu.Units
import PROOF.NesProofs.Apu.UnitsParts
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.System.DmcStall
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Sound

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem sample_channel_reads_its_length_then_stops : NesSpec.sample_channel_reads_its_length_then_stops := by
  unfold NesSpec.sample_channel_reads_its_length_then_stops
  exact ⟨@Nes.Apu.Proofs.T_APU_3_wrap,
    @Nes.Apu.Proofs.T_APU_3_length,
    @Nes.Apu.Proofs.T_APU_3_loop,
    @Nes.Apu.Proofs.T_APU_3_irq,
    @Nes.Apu.Proofs.T_APU_3_stall,
    @Nes.System.Proofs.DmcStall.T_APU_3_stall_used,
    @Nes.System.Proofs.DmcStall.stall_console,
    @Nes.System.Proofs.DmcStall.stall_waits_on_write,
    @Nes.System.Proofs.DmcStall.request_rule,
    @Nes.System.Proofs.DmcStall.dmc_halt_condition,
    @Nes.System.Proofs.DmcStall.sample_bytes_in_order,
    runFrame_steps⟩

theorem frame_sequencer_clocks_on_documented_cycles : NesSpec.frame_sequencer_clocks_on_documented_cycles := by
  unfold NesSpec.frame_sequencer_clocks_on_documented_cycles
  exact ⟨@Nes.Apu.Proofs.T_APU_1_four_step,
    @Nes.Apu.Proofs.T_APU_1_five_step,
    @Nes.Apu.Proofs.T_APU_1_irq,
    @Nes.Apu.Proofs.T_APU_1_immediate,
    @Nes.Apu.Proofs.fcBus_write_bits,
    @Nes.Apu.Proofs.fcBus_units_clocked,
    @Nes.System.Proofs.FrameCounterBus.fcBus_console_registers,
    @Nes.System.Proofs.FrameCounterBus.fcBus_read_clears_in_step⟩

theorem tone_and_noise_units_behave_as_documented : NesSpec.tone_and_noise_units_behave_as_documented := by
  unfold NesSpec.tone_and_noise_units_behave_as_documented
  exact ⟨@Nes.Apu.Proofs.lengthTable_values,
    @Nes.Apu.Proofs.length_halt,
    @Nes.Apu.Proofs.envelope_decay,
    @Nes.Apu.Proofs.sweep_mute,
    @Nes.Apu.Proofs.pulse1_negate_ones_complement,
    @Nes.Apu.Proofs.pulse2_negate_twos_complement,
    @Nes.Apu.Proofs.noise_lfsr_period,
    @Nes.Apu.Proofs.length_load,
    @Nes.Apu.Proofs.length_dec,
    @Nes.Apu.Proofs.envelope_clock,
    @Nes.Apu.Proofs.sweep_silences,
    @Nes.Apu.Proofs.channel_negate_mode,
    @Nes.Apu.Proofs.noise_uses_mode,
    @Nes.Apu.Proofs.sweep_up⟩

theorem mixing_levels_follow_documented_formula : NesSpec.mixing_levels_follow_documented_formula := by
  unfold NesSpec.mixing_levels_follow_documented_formula
  exact ⟨@Nes.Apu.Proofs.T_APU_2_mono_p1,
    @Nes.Apu.Proofs.T_APU_2_mono_p2,
    @Nes.Apu.Proofs.T_APU_2_mono_t,
    @Nes.Apu.Proofs.T_APU_2_mono_n,
    @Nes.Apu.Proofs.T_APU_2_mono_d,
    @Nes.Apu.Proofs.T_APU_2_pulseTable,
    @Nes.Apu.Proofs.T_APU_2_tndTable,
    @Nes.Apu.Proofs.T_APU_2_pulseTable_err,
    @Nes.Apu.Proofs.T_APU_2_tndTable_err,
    @Nes.Apu.Proofs.mixSample_runtime_tables,
    @Nes.Apu.Proofs.mixSample_formula,
    @Nes.Apu.Proofs.mixSample_monotone,
    @Nes.Apu.Proofs.mixSample_wiring,
    @Nes.Apu.Proofs.mixSample_error⟩

theorem emulator_mixing_tables_hold_documented_levels : NesSpec.emulator_mixing_tables_hold_documented_levels :=
  @Nes.Apu.Proofs.mixSample_runtime_tables

theorem mixing_function_never_overflows : NesSpec.mixing_function_never_overflows :=
  @Nes.Apu.Proofs.mixSample_formula

theorem output_sample_mixes_all_five_channels : NesSpec.output_sample_mixes_all_five_channels :=
  @Nes.Apu.Proofs.mixSample_wiring

end NesProofs
