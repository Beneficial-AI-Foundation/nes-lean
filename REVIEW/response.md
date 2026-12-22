# Response to the three reviews

One line for each finding of [REVIEW_PLAN.md](../REVIEW_PLAN.md) section 4. The names S01 to S35 are
the specs as the reviews saw them (commit `359e024`), with today's name behind the arrow where phase R
renamed the spec. "Added" names parts of today's spec (`NesSpec.Parts.<spec>.<part>`) or helper specs
that it includes; the proofs are the theorems `NesProofs.<spec>`, all with only the three standard
axioms. "Correctness README" and "Stability README" are the ones in
`SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/`. Where the emulator differs from a real NES the answer is in
the English, not in the code (decision D7).

## The 35 specs

| | Spec | Answer |
|---|---|---|
| S01 | `rejects_non_nes_files` | Also stated for the loader the emulator uses: `Cart.load` accepts no such file. |
| S02 | `game_cannot_change_its_cartridge` | Added `console_keeps_cartridge`: clock steps, frames with and without sound, reset and buttons keep the cartridge. |
| S03 | `cartridge_reads_stay_in_bounds` | Added `cpuRead_prg`, `ppuRead_chrRom`, `ppuRead_chrRam`, `cart_bus`, `regWrite_bank_lt_all`; the six parts that held for any implementation are removed (D2). |
| S04 | `sound_levels_in_range` | Added `mixing_function_never_overflows`, `output_sample_mixes_all_five_channels`, `T_APU_2_pulseTable_err`, `T_APU_2_tndTable_err`; the English says the emulator's own mixer saturates and never wraps. |
| S05 | `cycle_model_matches_instruction_model` | Branches are included without a condition (`T_REF_1_branch`, `T_REF_1`; D4); added `core_runs_microStep`, `T_SYS_4_cpu_projection`, `runFrame_steps`. The English says "flat memory"; the console's own bus is an open obligation in the Correctness README. |
| S06 | `reference_test_cases` → `recorded_processor_tests_pass` | The English says which 31 cases and which model; `lake test` compares them with the upstream records (`SRC/LEAN/Test/ReferenceCases.lean`). |
| S07 | `arithmetic_is_correct` | Added `T_CPU_2_rol`, `T_CPU_2_ror`. |
| S08 | `fast_arithmetic_matches_reference` | Addition, subtraction and the zero and negative flags have their own spec: `fast_add_subtract_matches_reference`. |
| S09 | `instruction_decoding` → `instruction_bytes_decode_as_documented` | Added `T_CPU_3_jam_bytes`, `T_CPU_3_halt_uop`, `T_CPU_3_pos_inv`, `T_CPU_3_halt_jam`, `T_CPU_3_halt_does`; the English says that the emulator's own table is the reference. |
| S10 | `instruction_timing_table` → `instruction_cycle_counts_match_formula` | The English says what the formula depends on and that the extra cycles of taken branches are in the spec of S11. |
| S11 | `addressing_and_cycles` → `addresses_and_cycle_counts_as_documented` | Added `T_CPU_5_resolve_zp`, `T_CPU_5_resolve_rel`, `T_CPU_5_step_branch_pc`, `T_CPU_5_micro_zp`, `T_CPU_5_micro_abs`, `T_CPU_5_micro_branch`, `T_CPU_5_pageCross`. |
| S12 | `stack_push_pull` → `stack_pull_returns_pushed_byte` | Added `T_CPU_6_pha_pla_core`, on the clocked core the console runs. |
| S13 | `interrupt_masking` → `masked_interrupt_requests_never_taken` | Added `T_CPU_7_irq_masked_any` (any line pattern) and `T_CPU_7_irq_masked_console`; the English excludes a request already latched at the start. |
| S14 | `nmi_hijack` → `pending_nmi_takes_over_interrupt_vector` | Added `T_CPU_7_hijack_irq`, `T_CPU_7_hijack`, `T_CPU_7_hijack_mid`, `T_CPU_7_hijack_late`, `T_CPU_7_brk`, `T_CPU_7_entry`; the English gives cycles 1 to 4 against 5 to 7. |
| S15 | `nmi_latency` → `nmi_stays_pending_until_served` | Added `T_CPU_7_nmi_held`, `T_CPU_7_nmi_held_console`, `T_CPU_7_nmi_latency_edge`; the remaining cases are open obligations in the Correctness README. |
| S16 | `clocks_and_frames` → `clocks_stay_in_step_and_count_frames` | Added `T_SYS_1_dots` (three real picture-chip dots per cycle) and `runFrame_steps`. |
| S17 | `save_states` → `save_then_load_restores_state` | The English speaks of the emulator's save-state functions; the Correctness README says that no shipped program saves or loads. |
| S18 | `replay` → `runs_are_determined_by_inputs` | The two trivial parts are removed (D1); added `T_REF_4_inputs_applied`, `runScript_eq_runFrames`. |
| S19 | `sprite_memory_copy` → `sprite_copy_finishes_in_513_or_514_cycles` | Restated: the pause ends and the bytes arrive (`oam_dma_dmc_idle_ram`, `runFrame_steps`), with no sample playing. |
| S20 | `interrupt_wiring` → `interrupt_lines_wired_as_on_console` | The English states the conditions that were hidden. |
| S21 | `controllers` → `controller_reads_return_buttons_in_order` | Added `controllers_bus`, `controllers_step`, `controllers_step_write`, `controller_writes_idle`, `controller_writes_release`, `runFrame_steps`. |
| S22 | `mirrored_addresses` → `memory_map_mirrors_as_on_console` | Added the parts on the buses (`T_BUS_1_ram_bus`, `T_BUS_1_ppuReg_bus`, `T_BUS_1_ppuReg_select`, `T_BUS_1_ppu_bus_wrap`, `T_BUS_1_nametable_bus`, `T_BUS_1_palette_index`, `T_BUS_1_palette_bus`) and `T_BUS_1_fourScreen_as_vertical`; the English says that four-screen cartridges are not supported. |
| S23 | `cartridge_reads` → `cartridge_reads_return_original_bytes` | Added `cart_bus`, `T_SYS_4_step_cpu`, `runFrame_steps`, `nrom_prg_linear`, `mmc3_reset_vector_bank`, `chrOffset_wrap` and the bank layouts of G5; the English states the size conditions. |
| S24 | `mmc1_chip` → `mmc1_loads_registers_one_bit_per_write` | Added `T_CART_3_commit_frame`, `T_CART_3_reset_frame`, `T_CART_3_timed`; the English states the filter for writes on consecutive cycles. |
| S25 | `mmc3_chip` → `mmc3_line_counter_follows_sharp_revision` | Added `T_CART_4_reload`, `T_CART_4_decrement`, `T_CART_4_filter` and the full-state parts; the name and the English say Sharp revision, and MMC3A is not modelled. |
| S26 | `frame_timing` → `frames_have_console_timing` | Added `T_PPU_1_frame_dots_dot`, `T_PPU_1_odd_frame_dot`, `T_PPU_1_vblank_set_dot`, `T_PPU_1_vblank_clear_dot`, on the dot the console runs; the English says "computed, not measured". |
| S27 | `video_memory_reads` → `video_memory_reads_behave_as_on_chip` | Added `nes_cpuRead_2007`, `T_SYS_4_step_cpu`, `runFrame_steps`; the English names what is not modelled: the address increment while the picture is drawn, and greyscale. |
| S28 | `frame_end_interrupt` → `frame_end_interrupt_fires_as_on_chip` | Added `T_PPU_5_nmi_at_vblank_dot`, `T_PPU_5_suppress_dot`, `T_PPU_5_enable_exact`. |
| S29 | `sprite_selection` → `sprite_search_picks_first_eight_on_line` | Added `T_PPU_3_ppuDot`, proved again with the standard axioms; the English says "with rendering enabled" and that the search always starts at sprite 0. |
| S30 | `sample_channel` → `sample_channel_reads_its_length_then_stops` | Added `T_APU_3_stall_used`, `stall_console`, `stall_waits_on_write`, `request_rule`, `dmc_halt_condition`, `sample_bytes_in_order`; the cost of a fetch that overlaps a sprite copy is not covered, as the English says. |
| S31 | `frame_sequencer` → `frame_sequencer_clocks_on_documented_cycles` | Added `write_bits`, `units_clocked`, `console_registers`, `read_clears_in_step`; the English states where a `$4015` read differs from the real chip. |
| S32 | `tone_and_noise_channels` → `tone_and_noise_units_behave_as_documented` | Added `length_load`, `length_dec`, `envelope_clock`, `sweep_silences`, `channel_negate_mode`, `noise_uses_mode`, `sweep_up`; the English says "in long mode". |
| S33 | `mixing` → `mixing_levels_follow_documented_formula` | Added `emulator_mixing_tables_hold_documented_levels`, `mixing_function_never_overflows`, `output_sample_mixes_all_five_channels`, `sample_monotone`, `sample_error`. |
| S34 | `program_reasoning_rules` → `program_proof_rules_are_sound` | Accepted by the reviews; no change was asked for. |
| S35 | `example_programs` → `example_programs_are_correct` | The three parts about a Lean function are replaced by `hb_region_ntsc`, `hb_region_pal`, `hb_region_dendy`, which are about the routine's own bytes (D3). |

## The gaps

| | Gap | Answer |
|---|---|---|
| G1 | Wrong addition and subtraction would pass | New spec `fast_add_subtract_matches_reference`. |
| G2 | Branches in the running processor | `T_REF_1_branch` and `core_runs_microStep` in `cycle_model_matches_instruction_model`; the branch parts of S11. |
| G3 | Halts and data of the sample channel | `dmc_halt_condition` and `sample_bytes_in_order` in `sample_channel_reads_its_length_then_stops`. |
| G4 | Valid game files load | New spec `valid_files_load`, for iNES 1.0 files without a trainer. |
| G5 | Cartridge bank layouts | `nrom_prg_linear`, `mmc3_reset_vector_bank`, `uxrom_prg_banks`, `uxrom_bank_select`, `axrom_prg_banks`, `axrom_bank_select`, `mmc1_prg_32k`, `mmc1_prg_first_fixed`, `mmc1_prg_last_fixed` in `cartridge_reads_return_original_bytes`; what is left is in the Correctness README, "Cartridge scope". |
| G6 | What the user sees and hears | `sweep_up` is in. Deferred to phase 7: the whole picture (proved only with an extra axiom), the image and sound files, the downsampler and the triangle channel. |
| G7 | Inputs from the front end | `controller_writes_idle` and `controller_writes_release` are in. Deferred to phase 7: `--input` parsing and the reset key, which need the command line and the player as library modules. |
| G8 | Inputs reach each frame | `T_REF_4_inputs_applied` in `runs_are_determined_by_inputs`. |
| G9 | Unofficial opcodes, a third `$2007` read in a row, save files from another board | Deferred to phase 7 (task 7.4): each needs statements of its own. |

The three suspicions of the second review are right. With 24 KB of CNROM graphics no write selects the
middle bank (the English of `cartridge_reads_return_original_bytes` says so). `nes run --help` gave the
wrong end of a frame and is corrected. `Nes.reset` keeps the second copy of the `$2007` buffer; by
reading the code, only a program that was running from `$2007` itself could notice it, so the code
stays (rule R6).

## The README claims

| | Claim | Answer |
|---|---|---|
| H1 | "A formally verified NES emulator in Lean 4" | Reworded: the first lines of the README say that many properties are proved and that games running as on a real NES is tested, not proved; "What is verified" says what is proved, what is tested and what is neither. |
| H2 | "The emulator is a pure state machine; the product is the native binary" | Follows, by the review; no change was asked for. |
| H3 | "Frames run on the clock at 60.0988 Hz" | Reworded in the README, "Play": the player aims at that rate, runs at most four frames per callback and drops any backlog. |
| H4 | "pick a ROM; it stays in the browser" | Reworded in the README, "In the browser", to what the source shows. |
| H5 | "a static site that needs no special server headers" | Reworded in the README, "In the browser": built without threads; not tested in a browser by CI. |

## The findings on the certificate

| | Finding | Answer |
|---|---|---|
| C1 | `replay` contained an equation of the form `x = x` | Removed; see S18. |
| C2 | The homebrew example was a fact about a Lean function, not about the 6502 routine | Replaced by statements about the routine's bytes; see S35. |
| C3 | The branch proof rested on an extra axiom | Proved again with the standard axioms; see S05. |
| C4 | The English appealed to the real chip and to outside test data | The specs name the NESdev page, test or rule they mean and what is not modelled; the 31 recorded cases are compared with the upstream files (S06). Agreement with a real NES is tested, not proved. |
| C5 | The range of the sound levels was a weak promise | It now also covers the mixer the emulator runs; see S04. |
