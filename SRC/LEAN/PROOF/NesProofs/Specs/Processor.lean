import PROOF.NesProofs.Cpu.AddressingParts
import PROOF.NesProofs.Cpu.Alu
import PROOF.NesProofs.Cpu.AluRotate
import PROOF.NesProofs.Cpu.AluStd
import PROOF.NesProofs.Cpu.Conformance
import PROOF.NesProofs.Cpu.Decode
import PROOF.NesProofs.Cpu.DecodeHalt
import PROOF.NesProofs.Cpu.Isa
import PROOF.NesProofs.Cpu.Refinement
import PROOF.NesProofs.Cpu.Refinement.Classes
import PROOF.NesProofs.Cpu.Refinement.CoreRuns
import PROOF.NesProofs.Cpu.Refinement.SuffixControl
import PROOF.NesProofs.Cpu.Refinement.SuffixRmw
import PROOF.NesProofs.Cpu.Refinement.SuffixStack
import PROOF.NesProofs.Cpu.Stack
import PROOF.NesProofs.Cpu.StackCore
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.Specs.SecondaryInterruptWiring
import PROOF.NesProofs.Specs.SecondaryMemoryAddressing
import PROOF.NesProofs.System.Interrupts
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Processor

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem cycle_model_matches_instruction_model : NesSpec.cycle_model_matches_instruction_model := by
  unfold NesSpec.cycle_model_matches_instruction_model
  exact ⟨@Nes.Cpu.Proofs.Refinement.T_REF_1_read,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_imm,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_imp,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_write,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_rmw,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_jsr,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_rts,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_rti,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_brk,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_jmpAbs,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_jmpInd,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_push,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_pull,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_jam,
    @Nes.Cpu.Proofs.Refinement.T_REF_1_branch,
    @Nes.Cpu.Proofs.Refinement.T_REF_1,
    @Nes.Cpu.Proofs.Refinement.core_runs_microStep,
    T_SYS_4_cpu_projection,
    runFrame_steps⟩

theorem recorded_processor_tests_pass : NesSpec.recorded_processor_tests_pass := by
  unfold NesSpec.recorded_processor_tests_pass
  exact ⟨@Nes.Cpu.Proofs.T_CPU_8_a9_lda_imm,
    @Nes.Cpu.Proofs.T_CPU_8_bd_lda_absx,
    @Nes.Cpu.Proofs.T_CPU_8_8d_sta_abs,
    @Nes.Cpu.Proofs.T_CPU_8_91_sta_indy,
    @Nes.Cpu.Proofs.T_CPU_8_69_adc_imm,
    @Nes.Cpu.Proofs.T_CPU_8_e9_sbc_imm,
    @Nes.Cpu.Proofs.T_CPU_8_2d_and_abs,
    @Nes.Cpu.Proofs.T_CPU_8_2c_bit_abs,
    @Nes.Cpu.Proofs.T_CPU_8_c9_cmp_imm,
    @Nes.Cpu.Proofs.T_CPU_8_0e_asl_abs,
    @Nes.Cpu.Proofs.T_CPU_8_6a_ror_acc,
    @Nes.Cpu.Proofs.T_CPU_8_ee_inc_abs,
    @Nes.Cpu.Proofs.T_CPU_8_ca_dex,
    @Nes.Cpu.Proofs.T_CPU_8_d0_bne,
    @Nes.Cpu.Proofs.T_CPU_8_4c_jmp_abs,
    @Nes.Cpu.Proofs.T_CPU_8_6c_jmp_ind,
    @Nes.Cpu.Proofs.T_CPU_8_20_jsr,
    @Nes.Cpu.Proofs.T_CPU_8_60_rts,
    @Nes.Cpu.Proofs.T_CPU_8_48_pha,
    @Nes.Cpu.Proofs.T_CPU_8_68_pla,
    @Nes.Cpu.Proofs.T_CPU_8_08_php,
    @Nes.Cpu.Proofs.T_CPU_8_28_plp,
    @Nes.Cpu.Proofs.T_CPU_8_00_brk,
    @Nes.Cpu.Proofs.T_CPU_8_40_rti,
    @Nes.Cpu.Proofs.T_CPU_8_18_clc,
    @Nes.Cpu.Proofs.T_CPU_8_38_sec,
    @Nes.Cpu.Proofs.T_CPU_8_aa_tax,
    @Nes.Cpu.Proofs.T_CPU_8_9a_txs,
    @Nes.Cpu.Proofs.T_CPU_8_a7_lax_zp,
    @Nes.Cpu.Proofs.T_CPU_8_c7_dcp_zp,
    @Nes.Cpu.Proofs.T_CPU_8_02_jam⟩

theorem arithmetic_is_correct : NesSpec.arithmetic_is_correct := by
  unfold NesSpec.arithmetic_is_correct
  exact ⟨@Nes.Cpu.Proofs.T_CPU_1_adc,
    @Nes.Cpu.Proofs.T_CPU_1_sbc_eq_adc_compl,
    @Nes.Cpu.Proofs.T_CPU_1_cmp,
    @Nes.Cpu.Proofs.T_CPU_2_ror_rol,
    @Nes.Cpu.Proofs.T_CPU_2_rol_ror,
    @Nes.Cpu.Proofs.T_CPU_2_asl,
    @Nes.Cpu.Proofs.T_CPU_2_lsr,
    @Nes.Cpu.Proofs.T_CPU_2_rol,
    @Nes.Cpu.Proofs.T_CPU_2_ror⟩

theorem fast_arithmetic_matches_reference : NesSpec.fast_arithmetic_matches_reference := by
  unfold NesSpec.fast_arithmetic_matches_reference
  exact ⟨@Nes.Cpu.Proofs.T_REF_2_cmp,
    @Nes.Cpu.Proofs.T_REF_2_shifts,
    @Nes.Cpu.Proofs.T_REF_2_bit,
    @Nes.Cpu.Proofs.T_REF_2_incdec⟩

theorem fast_add_subtract_matches_reference : NesSpec.fast_add_subtract_matches_reference :=
  @Nes.Cpu.Proofs.AluStd.fast_add_subtract

theorem instruction_bytes_decode_as_documented : NesSpec.instruction_bytes_decode_as_documented := by
  unfold NesSpec.instruction_bytes_decode_as_documented
  exact ⟨@Nes.Cpu.Proofs.T_CPU_3_total,
    @Nes.Cpu.Proofs.T_CPU_3_jam,
    @Nes.Cpu.Proofs.T_CPU_3_struct,
    @Nes.Cpu.Proofs.T_CPU_3_struct_exact,
    @Nes.Cpu.Proofs.DecodeHalt.T_CPU_3_jam_bytes,
    @Nes.Cpu.Proofs.DecodeHalt.T_CPU_3_halt_uop,
    @Nes.Cpu.Proofs.DecodeHalt.T_CPU_3_pos_inv,
    @Nes.Cpu.Proofs.DecodeHalt.T_CPU_3_halt_jam,
    @Nes.Cpu.Proofs.DecodeHalt.T_CPU_3_halt_does⟩

theorem instruction_cycle_counts_match_formula : NesSpec.instruction_cycle_counts_match_formula := by
  unfold NesSpec.instruction_cycle_counts_match_formula
  exact ⟨@Nes.Cpu.Proofs.T_CPU_4_cycles,
    @Nes.Cpu.Proofs.T_CPU_4_pageCross⟩

theorem addresses_and_cycle_counts_as_documented : NesSpec.addresses_and_cycle_counts_as_documented := by
  unfold NesSpec.addresses_and_cycle_counts_as_documented
  exact ⟨@Nes.Cpu.Proofs.T_CPU_5_zp_page0,
    @Nes.Cpu.Proofs.T_CPU_5_zpPtr,
    @Nes.Cpu.Proofs.T_CPU_5_pageCross_unwrapped,
    @Nes.Cpu.Proofs.T_CPU_5_resolve_indexed,
    @Nes.Cpu.Proofs.T_CPU_5_step_cycles,
    @Nes.Cpu.Proofs.T_CPU_5_step_cycles_branch,
    @Nes.Cpu.Proofs.T_CPU_5_pc_wrap,
    @Nes.Cpu.Proofs.T_CPU_5_branchTarget,
    T_CPU_5_pageCross,
    @Nes.Cpu.Proofs.T_CPU_5_resolve_zp,
    @Nes.Cpu.Proofs.T_CPU_5_resolve_rel,
    @Nes.Cpu.Proofs.T_CPU_5_step_branch_pc,
    Nes.Cpu.Proofs.T_CPU_5_micro_zp,
    @Nes.Cpu.Proofs.T_CPU_5_micro_abs,
    Nes.Cpu.Proofs.T_CPU_5_micro_branch⟩

theorem stack_pull_returns_pushed_byte : NesSpec.stack_pull_returns_pushed_byte := by
  unfold NesSpec.stack_pull_returns_pushed_byte
  exact ⟨@Nes.Cpu.Proofs.T_CPU_6_pull_push,
    @Nes.Cpu.Proofs.T_CPU_6_pha_pla,
    @Nes.Cpu.Proofs.T_CPU_6_pha_pla_core⟩

end NesProofs
