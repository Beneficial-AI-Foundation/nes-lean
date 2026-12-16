# Plan: answering the three reviews of the specs

Design document for the `/next-wave` loop. The ledger is [PROGRESS.md](PROGRESS.md); the
commands and conventions are in [CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md).
[PLAN.md](PLAN.md) remains the emulator's design document and is not changed by this work.

## 1. The reviews

All three reviewed the specs listed in `specs.csv`. The two long ones pin commit `359e024`.

| | Review | Date | What it asks |
|---|---|---|---|
| R1 | [Claude review of the specifications, certificate 6136](https://drive.google.com/file/d/1oVxUscJzLc991oXznclhb8P_n9LOmPhs/view) | 9 Dec 2026 | Five findings on what the certificate's English promises. |
| R2 | [Spec review: the 35 specs named in specs.csv](https://docs.google.com/document/d/1BaLqXCH6eK4H3hrbYXcVxRfOx4bNymlr) | 10 Dec 2026 | Does each Lean statement say what its English says, and does it reach the code that runs? Score 54%: 2 accept, 2 accept with minor changes, 29 change the Lean, 2 change the English. Nine gaps. |
| R3 | [Second review of its claims (reverse Lamport)](https://docs.google.com/document/d/1Ww4NzN0disqrsaIePct67kjkIYQKBlzP) | 11 Dec 2026 | Does the repository's own argument establish each claim as written? 5 README claims (1 follows) and the 35 rows (15 follow, 16 do not, 1 not established, 3 indeterminate). |

R2 and R3 answer different questions. R2 counts a bridge only if the spec includes it; R3
accepts any bridge the repository proves. So R3 says "follows" on 12 rows where R2 asks for
a Lean change, and R3's "does not follow" rows are mostly English that promises hardware
behaviour the code does not model.

The Lean statements R2 proposes are copied in [REVIEW/statements.md](REVIEW/statements.md).

## 2. What `main` already addresses

Checked on 14 December 2026 against `main` = `359e024`.

**Nothing in the reviews has been fixed on `main`.** `main` is the commit R2 and R3
reviewed. The later pull requests (#19 to #22: macOS release, changelog, the VeriApps
Challenge file) were merged into the branch `veriapps/standard-layout`, not into `main`,
and none of them changes a spec.

What exists on `main` is part of the material the fixes need:

| State on `main` | Meaning | Where |
|---|---|---|
| **Proof in the repository** | The theorem that closes the finding is proved under `SRC/LEAN/PROOF` with the standard axioms, but the spec does not include it. The fix is to state it as a part and conjoin it. | `runScript_eq_runFrames`, `regWriteAt_eq_regWrite`, `regWriteAt_consecutive`, `prgOffset_fixed_last`, `lat_irq_from`, `stepCycle_pos`, `T_SYS_4_step_cpu`, `T_SYS_4_cpu_projection`, `runFrameAudio_fst`, `T_CPU_7_hijack`, `T_CPU_7_hijack_mid`, `T_CPU_7_brk`, `T_CPU_7_entry`, `T_CPU_7_nmi_latency_edge`, `T_CPU_5_pageCross` |
| **Proved only with `bv_decide`** | Proved, but with an extra axiom, so it cannot be conjoined yet. Already disclosed in `SPECS_FOR_HUMANS/Correctness/README.md`. | `T_REF_1`, `T_REF_1_branch` and `T_CPU_7_boundary_bound` (each only through the lemma `UInt16.ofLoHi_lo_hi`); `hb_measure` (only through `State.flags_setC` and `State.flags_setZN`); `T_PPU_3_ppuDot` (only through `advance_lt`, `packEval_status`, `evEq_ppuDot`, `or_hi5`); `T_REF_2_adc` (through `carry16`, `ovf8`), `T_REF_2_sbc`, `T_REF_2_nz`; `parse_serialize`; `T_PPU_6` |
| **Disclosed, English unchanged** | The limit is written down in a README, a code comment or the archived ledger, but the spec's English does not say it. | four-screen fallback, MMC3 Sharp behaviour, `$2007` during rendering, greyscale, OAMADDR at sprite evaluation, the `$4015` coincident read, DMC and sprite-copy overlap |
| **Open** | Neither statement nor proof is in the repository. R2 proved most of these in its own working folder; they have to be proved again here. | `runFrame_steps`, `cart_bus`, `sample_formula`, every new part in section 4 not named above |
| **Open and unproved anywhere** | R2 left it as `sorry`. | `core_runs_microStep`, `sample_error`, `valid_files_load` |

Each reviewer claim used below was checked against the source on `main`: for example
`T_REF_4_replay` is `runScript obs n s = runScript obs n s`, the three homebrew parts
evaluate `hb_classify` on a constant, and `T_REF_1_of_classes` takes `∀ c, ClassRefines c`
as a hypothesis. The axiom dependencies in the table are the output of `#print axioms` on
`main`. No reviewer claim was found to be wrong.

## 3. Rules for the response

- **R1. English and Lean say the same thing.** When the Lean of a spec changes, its English
  changes in the same task. `specs.csv` and the category READMEs are regenerated at the
  close of each phase.
- **R2. Add, do not weaken.** Every existing part stays. A replacement adds the review's
  new parts to the existing conjunction. Four exceptions, where a part is trivial or is
  replaced by a stronger one, are recorded as decisions D1 to D4 in the ledger.
- **R3. Standard axioms only.** A part is conjoined only when its proof uses nothing beyond
  `propext`, `Classical.choice`, `Quot.sound`. Phase 1 removes `bv_decide` from what the
  35 primaries need.
- **R4. Reach the code that runs.** The entry points are `nes run` (`Cart.load`, `powerOn`,
  `setButtons`, `runFrame`/`runFrameAudio`) and the players' `nes_core_load` and
  `nes_core_frame`. A statement about a function below `stepCycle` is joined to the entry
  points by the shared bridges of phase 1 (`runFrame_steps`, `cart_bus`, `sample_formula`,
  `sample_wiring`), unless its English names the helper, table or model it is about.
- **R5. Say what "as on the real chip" means.** English that names real hardware says which
  documented behaviour is meant and what is not modelled. Agreement with hardware is
  evidence from tests, not a theorem, and the category README says so.
- **R6. No behaviour changes.** Where R3 shows the code differs from hardware, the answer
  is to narrow the English and list the difference under "not modelled". Changing the
  emulator is a separate decision for the human (section 7).
- **R7. Hard parts do not block.** Three parts may be out of reach (section 6). If one is
  not proved after it has been split once, it is left out, its English is not claimed, and
  it is listed under "Open obligations" in the category README.

## 4. Findings and what each one becomes

Task numbers refer to `PROGRESS.md`. "S-block" means the block of that name in
`REVIEW/statements.md`. R1's five findings are C1 to C5.

### 4.1 The 35 specs

| # | Spec | R2 | R3 | On `main` | What to do | Task |
|---|---|---|---|---|---|---|
| S01 | `rejects_non_nes_files` | Change Lean: the parser is not `Cart.load` | Follows | Open | Add `∀ c, Cart.load b ≠ .ok c`; English names the loader | 2.1 |
| S02 | `game_cannot_change_its_cartridge` | Change Lean: no console function in it | Follows | Open | Add `console_keeps_cartridge` | 2.1 |
| S03 | `cartridge_reads_stay_in_bounds` | Change Lean: six parts are `Fin.isLt` | Follows | Open | Add the read parts, `cart_bus`, CNROM for every `k`; remove the six (D2) | 2.2 |
| S04 | `sound_levels_in_range` | Change Lean: bound is on `mix`, not `mixSample` | Follows (C5: weak) | Open | Add `sample_formula`, `sample_wiring`, the two table-error parts; English says "saturates" | 5.1 |
| S05 | `cycle_model_matches_instruction_model` | Change Lean: `microStep`, not `Core.complete`; stale JSR sentence | Does not follow: flat memory is not the console (`STA $8000` on NROM) | Branch proof in the repository, `bv_decide` through one lemma (C3) | Branches unconditional (D4); add `core_runs_microStep`, `T_SYS_4_cpu_projection`, `runFrame_steps`; English says "flat memory" | 1.1, 1.3, 3.5 |
| S06 | `reference_test_cases` | Accept, English | Indeterminate: never compared with the upstream files (C4) | Open | English per S-block; a test compares the 31 cases with the fetched files | 3.1, 3.9 |
| S07 | `arithmetic_is_correct` | Change Lean: rotates pinned only by "undo each other" | Follows | Open | Add `T_CPU_2_rol`, `T_CPU_2_ror` | 3.1 |
| S08 | `fast_arithmetic_matches_reference` | Accept; gap: ADC, SBC, Z/N | Follows | `bv_decide` only | New primary `fast_add_subtract_matches_reference` | 1.2 |
| S09 | `instruction_decoding` | Change Lean: "12 bytes stop the processor" not stated on the core | Indeterminate: no independent opcode list | Open | Add the five `T_CPU_3_*` parts; English says which table is the reference | 3.2 |
| S10 | `instruction_timing_table` | Accept, English | Follows | Open | English per S-block | 3.1 |
| S11 | `addressing_and_cycles` | Change Lean: any resolver passes | Follows | `T_CPU_5_pageCross` in the repository | Add the six `T_CPU_5_*` parts and `T_CPU_5_pageCross` | 3.3 |
| S12 | `stack_push_pull` | Change Lean: on `step`, not the clocked core | Follows | Open | Add `T_CPU_6_pha_pla_core` | 3.4 |
| S13 | `interrupt_masking` | Change Lean: only constant lines | Does not follow: a request already latched survives BRK | Open | Add the any-lines and console parts; English adds "with no request already latched" | 3.6 |
| S14 | `nmi_hijack` | Change Lean: IRQ case missing | Does not follow: the cut-off is cycle 5, when the vector is chosen | Secondaries in the repository | Add `T_CPU_7_hijack_irq` and the four secondaries; English gives the cut-off as cycles 1–4 against 5–7 | 3.7 |
| S15 | `nmi_latency` | Change Lean: "never lost" only on a fold | Does not follow: a handler that starts with JAM | Open | Add `T_CPU_7_nmi_held` and its console form; English excludes JAM and states the console conditions | 3.8 |
| S16 | `clocks_and_frames` | Change Lean: three dots per cycle only on counters | Follows | `stepCycle_pos` in the repository | Add `T_SYS_1_dots`, `runFrame_steps` | 4.1 |
| S17 | `save_states` | Change English: no entry point saves or loads | Follows | Open | English per S-block | 4.1 |
| S18 | `replay` | Change Lean: `x = x` | Follows (C1) | `runScript_eq_runFrames` in the repository | Remove the two trivial parts (D1); add `runScript_eq_runFrames`, `T_REF_4_inputs_applied`; English no longer says "recorded" | 4.2 |
| S19 | `sprite_memory_copy` | Change Lean: nothing says the pause ends; OAMADDR | Does not follow: 515 cycles when a sample byte is fetched during the copy | Open | Statement per S-block; English says "no sample playing" and "from OAMADDR" | 4.3 |
| S20 | `interrupt_wiring` | Change English: hidden conditions | Follows | Open | English per S-block | 4.1 |
| S21 | `controllers` | Change Lean: bus not mentioned | Follows | Open | Add the bus and clock parts, `runFrame_steps`, and `controller_writes` | 4.4 |
| S22 | `mirrored_addresses` | Change Lean: nine parts on unused decoders | Does not follow: four-screen cartridges | Fallback noted in code only | Add the eight bus parts and `T_BUS_1_fourScreen_as_vertical`; English discloses four-screen | 4.5 |
| S23 | `cartridge_reads` | Change Lean: bus not mentioned | Does not follow: CNROM with 4 KB of graphics data | `T_SYS_4_step_cpu`, `prgOffset_fixed_last` in the repository | Add `cart_bus`, `T_SYS_4_step_cpu`, `runFrame_steps`, `nrom_prg_linear`, `mmc3_reset_vector_bank`; English states the power-of-two condition | 2.3 |
| S24 | `mmc1_chip` | Change Lean: on `regWrite`, the console calls `regWriteAt` | Does not follow: the consecutive-write filter (`INC $E000`) | `regWriteAt_*` in the repository | Add the two frame parts and `T_CART_3_timed`; English states the filter | 2.4 |
| S25 | `mmc3_chip` | Change Lean: reload flag free | Does not follow: Sharp behaviour, not MMC3A | Sharp choice noted in tests | Add the five full-state parts; English says "Sharp revision" and "10 dots" | 2.5 |
| S26 | `frame_timing` | Change Lean: on `tick`, the emulator runs `dot` | Does not follow: a `$2002` read as line 241 begins | Open | Add the four `_dot` parts and the `dots` model; English says "computed" and "unless suppressed" | 4.6 |
| S27 | `video_memory_reads` | Change Lean: bus not mentioned | Does not follow: increment during rendering, greyscale | Limits noted in the archived ledger | Add `nes_cpuRead_2007`, `T_SYS_4_step_cpu`, `runFrame_steps`; English lists what is not modelled | 4.7 |
| S28 | `frame_end_interrupt` | Change Lean: on `tick`; NMI line free mid-frame | Does not follow: enabling after the flag was read | Open | Add the two `_dot` parts and `T_PPU_5_enable_exact`; English says "while the flag is still set" | 4.6 |
| S29 | `sprite_selection` | Change Lean: on `evalLine`, not `dot` | Does not follow: rendering off; OAMADDR | `T_PPU_3_ppuDot` in the repository, `bv_decide` | Re-prove without `bv_decide`, conjoin; English says "with rendering enabled" | 4.8 |
| S30 | `sample_channel` | Change Lean: stall is a value table | Does not follow: one cycle when a fetch overlaps a sprite copy | Overlap failures noted in tests | Add the console stall parts, `dmc_halt_condition`, `sample_bytes_in_order`; English says "3 or 4, outside sprite copies" | 5.3 |
| S31 | `frame_sequencer` | Change Lean: inhibit bit, unit clocking, `$4015` | Does not follow: a `$4015` read on the cycle the interrupt is set | Choice noted in the archived ledger | Add `write_bits`, `units_clocked`, `console_registers`; English states the coincident-read behaviour | 5.4 |
| S32 | `tone_and_noise_channels` | Change Lean: envelope start, muting, negate mode | Does not follow: short mode repeats after 93 steps | Open | Add the six parts and `sweep_up`; English says "in long mode" | 5.5 |
| S33 | `mixing` | Change Lean: monotone only for `mix` | Not established | Open | Add `runtime_tables`, `sample_formula`, `sample_monotone`, `sample_wiring`, `sample_error` | 5.2 |
| S34 | `program_reasoning_rules` | Accept | Follows | — | Nothing | — |
| S35 | `example_programs` | Change Lean: facts about a Lean function | Indeterminate (C2) | `hb_measure` in the repository, `bv_decide` | Replace the three `hb_classify_*` parts by `hb_region` triples (D3) | 5.6 |

### 4.2 Gaps R2 lists

| | Gap | What to do | Task |
|---|---|---|---|
| G1 | ADC and SBC that ignore the carry satisfy all 35 specs | New primary `fast_add_subtract_matches_reference`, proved by exhaustive kernel evaluation | 1.2 |
| G2 | Conditional branches in the running processor | Branches into the cycle model; `core_runs_microStep`; the branch parts of S11 | 1.3, 3.3, 3.5 |
| G3 | Sample-channel halts and data | `dmc_halt_condition`, `sample_bytes_in_order`. The cost of a fetch that overlaps a sprite copy stays unmodelled | 5.3 |
| G4 | Valid game files load | New primary `valid_files_load` | 2.6 |
| G5 | Cartridge bank layouts | `nrom_prg_linear`, `mmc3_reset_vector_bank`; then MMC1, UxROM and AxROM | 2.3, 6.2 |
| G6 | What the user sees and hears | `sweep_up` now. The frame image, the image and sound files, the downsampler and the triangle channel are phase 7 | 5.5, 7.x |
| G7 | Front-end inputs | `controller_writes` now. `--input` parsing and the reset key need `CODE.Main` and `CODE.Play.Core` as library modules: phase 7 | 4.4, 7.x |
| G8 | Inputs reach each frame | `T_REF_4_inputs_applied` | 4.2 |
| G9 | Unofficial opcodes, a third `$2007` read, foreign save files | Deferred (section 6) | — |

R2 also raised three suspicions it did not check. Task 6.1 checks them: CNROM with 24 KB
of graphics data cannot select bank 1; `nes run --help` says a frame ends at vblank start
while `runFrame` ends at dot (0,0); `Nes.reset` clears the `$2007` buffer but not its
back-to-back copy.

### 4.3 The five README claims (R3)

| | Claim | R3 | What to do | Task |
|---|---|---|---|---|
| H1 | "A formally verified NES emulator in Lean 4" | Not established | Reword once phases 1 to 5 are in: say what is proved, about which functions, and what is tested | 6.4 |
| H2 | "The emulator is a pure state machine; the product is the native binary" | Follows | Nothing | — |
| H3 | "Frames run on the clock at 60.0988 Hz" | Does not follow | Reword: the player aims at 60.0988 Hz, runs at most four frames per callback and drops any backlog | 1.8 |
| H4 | "pick a ROM; it stays in the browser" | Indeterminate | Reword to what the tracked source shows | 1.8 |
| H5 | "a static site that needs no special server headers" | Indeterminate | Reword: built without threads so that it needs no cross-origin isolation; not tested in a browser by CI | 1.8 |

## 5. Milestones

Each phase is one pull request to `main`, stacked on the previous one.

| Phase | Name | Exit criterion |
|---|---|---|
| 0 | Plan | `CLAUDE.md`, `REVIEW_PLAN.md`, `REVIEW/statements.md` and the ledger `PROGRESS.md` are in the repository, and the ledger's phase 1 has tasks with `Needs`, `Owns` and `Par` filled in. |
| 1 | Trust base and shared bridges | `#print axioms` shows only the three standard axioms for `Nes.Cpu.Proofs.Refinement.T_REF_1`, `NesProofs.cycle_model_matches_instruction_model`, `NesProofs.fast_add_subtract_matches_reference`, `NesProofs.runFrame_steps`, `NesProofs.cart_bus`, `NesProofs.sample_formula` and `NesProofs.sample_wiring`; `NesSpec.cycle_model_matches_instruction_model` has no part with the hypothesis `∀ c, ClassRefines c`; the README no longer makes claims H3 to H5 as written; build, test and guards 1 to 4 pass. |
| 2 | Game files, memory bounds and cartridges | Specs S01, S02, S03, S23, S24 and S25 contain the parts section 4.1 lists for them, with matching English; `valid_files_load` is a PRIMARY spec, or is recorded under rule R7; build, test and guards pass. |
| 3 | Processor and interrupts on the clocked core | Specs S05, S06, S07, S09 to S15 contain the parts section 4.1 lists, with matching English (`core_runs_microStep` may fall under rule R7); `lake test` compares the 31 reference cases with the fetched SingleStepTests files and passes; build, test and guards pass. |
| 4 | Console and picture | Specs S16 to S22 and S26 to S29 contain the parts section 4.1 lists, with matching English; build, test and guards pass. |
| 5 | Sound and example programs | Specs S04, S30 to S33 and S35 contain the parts section 4.1 lists, with matching English (`sample_error` may fall under rule R7); build, test and guards pass. |
| 6 | Claims and close-out | README claim H1 is reworded; `REVIEW/response.md` has one line for each of S01 to S35, G1 to G9, H1 to H5 and C1 to C5, giving the theorem or the README entry that answers it; guard 2 reports every spec in `specs.csv`; build, test and guards pass. |
| 7 | The picture and the outputs (outside the loop's scope) | Not started by the loop. See section 6. |

## 6. Hard parts and what is deferred

Hard parts (rule R7 applies):

| Part | Why it is hard | Task |
|---|---|---|
| `core_runs_microStep` | All 256 opcodes of the clocked core against `microStep`; R2 checked it only by evaluation | 3.5 |
| `valid_files_load` | Needs `parse_serialize` without `bv_decide` | 1.7, 2.6 |
| `sample_error` | 31 × 32768 cases of rational arithmetic | 5.2 |

Two items look hard but are small, by the axiom output on `main`: `T_PPU_3_ppuDot` needs
four bit-level lemmas re-proved (task 4.8), and `T_REF_1` with branches needs one (task
1.1). Task 1.1 also re-proves eight flag lemmas in `CODE/Nes/Cpu/Types.lean`, which
rebuilds every proof file once.

Deferred, with the reason:

- **The still-frame theorem `T_PPU_6` without `bv_decide`** (part of G6): about 90 uses of
  `bv_decide` across `Shifter.lean`, `StaticFrameBg.lean`, `StaticFrameSpr.lean` and
  `Sprite0.lean`. It is the largest single item and no spec in `specs.csv` depends on it.
- **Image, WAV and PCM outputs, the downsampler, the triangle channel** (G6): new
  statements about `Frontend/*`, none proposed by a reviewer.
- **`--input` parsing, the reset key, the CLI loop** (G7): `CODE.Main` and `CODE.Play.Core`
  are executable roots, not library modules that SPEC can import. Making them importable is
  a build change.
- **Unofficial opcodes, a third consecutive `$2007` read, foreign save files** (G9): R2
  marks them minor; tests cover the first.
- **The two-cycle cost when a sample fetch overlaps a sprite copy** (G3, S30): the emulator
  does not model it and two test ROMs fail on it.

## 7. Decisions for the human

The loop does not wait for these. Each has a default, recorded in the ledger under
"Blocked / questions for the human".

1. **Pull requests #19 to #22 are not on `main`.** They were merged into
   `veriapps/standard-layout` after #18 had landed. `SPEC/Challenge.lean` restates the 35
   primaries, so once it reaches `main` it has to be regenerated at every phase close.
   Default: the loop works from `main` as it is.
2. **Code or English where the emulator differs from hardware** (S22 four-screen, S23 odd
   CNROM sizes, S25 MMC3A, S27 `$2007` during rendering and greyscale, S29 OAMADDR, S30
   fetch overlap, S31 `$4015` coincident read). Default: English (rule R6). The cheap code
   alternative for S22 and S23 is to reject such files at load.
3. **Evidence for the browser claims H4 and H5.** Default: reword. The alternative is a CI
   step that serves the built site and loads it in a headless browser, which adds a
   dependency.
4. **`bv_decide` in the axiom registry.** `Test/Axioms.lean` keeps allowing it, because the
   picture theorem still needs it. Default: no change until phase 7.
