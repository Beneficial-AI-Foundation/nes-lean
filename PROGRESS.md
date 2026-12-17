# nes-lean progress ledger

Maintained by `/next-wave`. The orchestrator is the only writer of this file.
Parallel limit: 4
Loop scope: phases 1–6 and R
Usage gate: 95%
Design document: REVIEW_PLAN.md (phases 0–7); REVIEW/veriapps-2026-12-17.md (phase R)
Phase order: 0, 1, 2, R, 3, 4, 5, 6, 7. **Phase R is the priority phase**: for selection and
for stacking it counts as lower than phase 3 and higher than phase 2, so it is the current
phase until every R task is `done` and its exit criterion is ticked. Phase 3's branch is then
cut from `phase-R-veriapps-review` (or from `origin/main` once #R is merged).

Run it with `/loop /next-wave`. The ledger of the original build (milestones M0–M7, with
its gotchas and decisions) is archived as [PROGRESS-M0-M7.md](PROGRESS-M0-M7.md).

## How to read this file
* Status: `todo` · `doing (date)` · `done (date)` · `blocked (why)` · `split (into …)`.
* Needs: task IDs that must be `done` before this one starts.
* Owns: the files or directories this task may create or modify. Tasks whose Owns
  overlap never run in the same wave unless both are `wt` and the overlap is one of the
  shared files `CLAUDE.md` lists (umbrella modules, a spec group file and its proof file
  when the tasks edit different PRIMARY specs, the test registries).
* Par: `new` (creates new files or edits documentation only; shared checkout; no build) ·
  `wt` (edits Lean files; own git worktree; builds and tests there) ·
  `solo` (the orchestrator does it alone).
* Path prefixes: `H/` = `SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/`, `S/` =
  `SRC/LEAN/SPEC/NesSpec/SECONDARY_SPECS/`, `M/` = `SRC/LEAN/SPEC/NesSpec/Model/`, `P/` =
  `SRC/LEAN/PROOF/NesProofs/`, `C/` = `SRC/LEAN/CODE/Nes/`, `T/` = `SRC/LEAN/Test/`.
* `S01`…`S35`, `G1`…`G9`, `H1`…`H5`, `C1`…`C5`: the findings in `REVIEW_PLAN.md` section 4.
  "S-block X": the block named X in `REVIEW/statements.md`. `D1`…: the Decisions below.
* Every task that changes a spec also changes its English docstring as `REVIEW_PLAN.md`
  section 4 and the S-block's "Written:" line say, and reports `#print axioms` for each
  theorem it adds or re-proves.
* A phase's last task is its close, done `solo`: regenerate `specs.csv` and the spec graph
  (`SPEC/dependencies.json`, `SPEC/DEPENDENCIES.md`), reclassify PRIMARY and SECONDARY
  from the graph, bring the category READMEs up to date ("Proved here", open obligations,
  the `bv_decide` list, what is not modelled), add the phase's theorems to the registry in
  `T/Axioms.lean`, run the build, the tests and guards 1 to 4, then check the exit
  criterion.

## Current wave
(empty)

## Branches and PRs
| Phase | Branch | Base | PR | State |
|---|---|---|---|---|
| 0 | `phase-0-review-plan` | `origin/main` | [#23](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/23) | ready (2026-12-14) |
| 1 | `phase-1-trust-base` | `phase-0-review-plan` | [#24](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/24) | merged |
| 2 | `phase-2-cartridges` | `phase-1-trust-base` | [#25](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/25) | merged |
| R | `phase-R-veriapps-review` | `origin/main` (`6181798`, tag `v0.1.0-poc.5`) | [#30](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/30) | ready (2026-12-17) |
| 3 | `phase-3-processor` | `phase-R-veriapps-review` | [#31](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/31) | ready (2026-12-17) |
| 4 | `phase-4-console-picture` | `phase-3-processor` | [#32](https://github.com/Beneficial-AI-Foundation/nes-lean/pull/32) | draft |
| 5 | `phase-5-sound-programs` | `phase-4-console-picture` | — | none |
| 6 | `phase-6-close-out` | `phase-5-sound-programs` | — | none |

States: none · draft · awaiting-ci · ready (<date>) · changes-requested · merged · closed.

## Phase 0 — Plan
`REVIEW_PLAN.md` section 5, row 0. Exit: `CLAUDE.md`, `REVIEW_PLAN.md`, `REVIEW/statements.md` and the ledger `PROGRESS.md` are in the repository, and the ledger's phase 1 has tasks with `Needs`, `Owns` and `Par` filled in.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 0.1 | Read the three reviews and check every finding against `main` (`REVIEW_PLAN.md` sections 1, 2, 4) | — | `REVIEW_PLAN.md` | solo | done (2026-12-14) |
| 0.2 | Copy the spec review's proposed statements into the repository | — | `REVIEW/statements.md` | solo | done (2026-12-14) |
| 0.3 | `CLAUDE.md` with the commands, the worktree recipe and the conventions the loop needs; baseline build and guards | — | `CLAUDE.md` | solo | done (2026-12-14) |
| 0.4 | This ledger; archive the M0–M7 ledger | 0.1 | `PROGRESS.md`, `PROGRESS-M0-M7.md`, `README.md`, `CONTRIBUTING.md` | solo | done (2026-12-14) |

Exit criterion checked: [x]

## Phase 1 — Trust base and shared bridges
`REVIEW_PLAN.md` section 5, row 1. Exit: `#print axioms` shows only the three standard axioms for `Nes.Cpu.Proofs.Refinement.T_REF_1`, `NesProofs.cycle_model_matches_instruction_model`, `NesProofs.fast_add_subtract_matches_reference`, `NesProofs.runFrame_steps`, `NesProofs.cart_bus`, `NesProofs.sample_formula` and `NesProofs.sample_wiring`; `NesSpec.cycle_model_matches_instruction_model` has no part with the hypothesis `∀ c, ClassRefines c`; the README no longer makes claims H3 to H5 as written; build, test and guards 1 to 4 pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 1.1 | Re-prove in place, without `bv_decide` and with the statements unchanged: `UInt16.ofLoHi_lo_hi`, `lo_ofLoHi`, `hi_ofLoHi`, `ofLoHi_eq_add` (`C/Prelude/Bits.lean`), `Flags.toByte_ofByte` and `State.flags_setC`, `_setZ`, `_setI`, `_setD`, `_setV`, `_setN`, `_setZN` (`C/Cpu/Types.lean`). Leave `smoke_bv_decide`. On `main`, `T_REF_1`, `T_REF_1_branch` and `T_CPU_7_boundary_bound` have `ofLoHi_lo_hi` as their only non-standard axiom, and `hb_measure` has only `flags_setC` and `flags_setZN`: report `#print axioms` for these four and for `all_classes_refine`, `T_CPU_6_stack_page`, `hb_classify_tail` | — | `C/Prelude/Bits.lean`, `C/Cpu/Types.lean` | wt | done (2026-12-14) |
| 1.2 | G1, S08: new PRIMARY `fast_add_subtract_matches_reference` (S-block of that name, four conjuncts), proved by exhaustive kernel evaluation. Update the parenthesis in the English of `fast_arithmetic_matches_reference` | — | `H/Correctness/Processor.lean`, `P/Cpu/AluStd.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-14) |
| 1.3 | S05, G2, C3 (D4): add the branch class as a part of `cycle_model_matches_instruction_model` and replace the part `T_REF_1_of_classes` by the unconditional `T_REF_1_stmt`. If `T_REF_1_branch` still has a non-standard axiom after 1.1, remove it. English: drop "except conditional branches" and the JSR condition (S-block `cycle_model_matches_instruction_model`, "Written:") | 1.1 | `H/Correctness/Processor.lean`, `P/Cpu/Refinement.lean`, `P/Cpu/Refinement/SuffixBranch.lean`, `P/Specs/Processor.lean` | wt | done (2026-12-14) |
| 1.4 | SECONDARY `runFrame_steps` (S-block "Shared bridges") (D5) | — | `S/FrameRunner.lean` (new), `P/System/FrameRunner.lean` (new), `P/Specs/SecondaryFrameRunner.lean` (new) | wt | done (2026-12-14) |
| 1.5 | SECONDARY `cart_bus` (S-block "Shared bridges") (D5) | — | `S/CartridgeBus.lean` (new), `P/System/CartBus.lean` (new), `P/Specs/SecondaryCartridgeBus.lean` (new) | wt | done (2026-12-14) |
| 1.6 | SECONDARY `sample_formula`, `sample_wiring` (S-block "Shared bridges") and `runtime_tables` (S-block `mixing`) (D5) | — | `S/SoundMixing.lean`, `P/Apu/MixSample.lean` (new), `P/Specs/SecondarySoundMixing.lean` | wt | done (2026-12-14) |
| 1.7 | Re-prove `parse_serialize` without `bv_decide`, statement unchanged | — | `P/Cart/Ines.lean` | wt | done (2026-12-14) |
| 1.8 | H3, H4, H5: reword the three README sentences as `REVIEW_PLAN.md` section 4.3 says | — | `README.md` | new | done (2026-12-14) |
| 1.9 | Phase close | 1.1–1.8 | generated and summarising files | solo | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14)

## Phase 2 — Game files, memory bounds and cartridges
`REVIEW_PLAN.md` section 5, row 2. Exit: specs S01, S02, S03, S23, S24 and S25 contain the parts `REVIEW_PLAN.md` section 4.1 lists for them, with matching English; `valid_files_load` is a PRIMARY spec, or is recorded under rule R7; build, test and guards pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 2.1 | S01: add `∀ c, Cart.load b ≠ .ok c` to `rejects_non_nes_files`. S02: add the part `console_keeps_cartridge` to `game_cannot_change_its_cartridge` (S-blocks of those names) | — | `H/Security/GameFiles.lean`, `P/System/CartridgeKept.lean` (new), `P/Specs/GameFiles.lean` | wt | done (2026-12-14) |
| 2.2 | S03 (D2): add the three read parts, `cart_bus` and the CNROM part for every `k` (S-block `cartridge_reads_stay_in_bounds`); remove the six `Fin.isLt` parts; keep `regWrite_bank_le` and `regWrite_bank_lt` | 1.5 | `H/Stability/MemoryBounds.lean`, `P/Cart/ReadBounds.lean` (new), `P/Specs/MemoryBounds.lean` | wt | done (2026-12-15) |
| 2.3 | S23, G5: conjoin `cart_bus`, `T_SYS_4_step_cpu`, `runFrame_steps`, `nrom_prg_linear`, `mmc3_reset_vector_bank` (from `prgOffset_fixed_last`) into `cartridge_reads`. English: the CNROM clause holds for a power-of-two number of 8 KB banks; other sizes wrap. Check R2's suspicion about 24 KB CNROM and report | 1.4, 1.5 | `H/Correctness/Cartridges.lean`, `P/Cart/Layouts.lean` (new), `P/Specs/Cartridges.lean` | wt | done (2026-12-15) |
| 2.4 | S24: add `T_CART_3_commit_frame`, `T_CART_3_reset_frame`, `T_CART_3_timed` (from `regWriteAt_eq_regWrite`, `regWriteAt_consecutive`) to `mmc1_chip`. English states the consecutive-write filter | — | `H/Correctness/Cartridges.lean`, `P/Cart/MMC1.lean`, `P/Specs/Cartridges.lean` | wt | done (2026-12-14) |
| 2.5 | S25: add `T_CART_4_reload`, `_decrement`, `_filter`, `_enable`, `_latch` to `mmc3_chip`. English: Sharp revision (a reload from 0 to 0 raises the interrupt), 10-dot filter | — | `H/Correctness/Cartridges.lean`, `P/Cart/MMC3.lean`, `P/Specs/Cartridges.lean` | wt | done (2026-12-15) |
| 2.6 | G4: new PRIMARY `valid_files_load` (S-block of that name), built on `parse_serialize`. Hard part (rule R7) | 1.7 | `H/Correctness/Cartridges.lean`, `P/Cart/Load.lean` (new), `P/Specs/Cartridges.lean` | wt | done (2026-12-15) |
| 2.7 | Phase close | 2.1–2.6 | generated and summarising files | solo | done (2026-12-15) |

Exit criterion checked: [x] (2026-12-15)

## Phase R — VeriApps review of 17 December 2026 (priority)
`REVIEW/veriapps-2026-12-17.md` (findings VA-1 to VA-13; read it before every R task). Phase R
runs before phase 3 (see "Phase order" above). Exit: VA-2, VA-3, VA-4, VA-5, VA-6 to VA-9
and VA-11 are answered as the tasks say; the GitHub release `v0.1.0-poc.5` exists with its
Linux, macOS and Windows assets (R.3); `REVIEW/veriapps-2026-12-17.md` has a "Response" section with
one line per VA finding (the commit, the theorem or the Q number that answers it); `#print
axioms` is standard for every theorem the phase adds; build, `lake test` and guards 1 to 4
pass; the Mac binary built from the branch prints `nes-lean 0.1.0-poc.5` for `--version`
(the release name does not change in this phase).

Rules for this phase: no emulator behaviour changes (D7); every spec whose Lean changes gets
its English changed in the same task; English-only tasks narrow the wording, never widen it;
spec names change only in R.8 (D12), which runs after every other spec task of the phase.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| R.1 | VA-2 (D3, brought forward from 5.6): move `hb_code`, `hb_inv`, `hb_cnt` to the Model; replace the three `hb_classify_*` parts of `example_programs` by parts stated on the routine's bytes (`hb_region 0xA93 0`, `hb_region 0xBCE 1`, `hb_region 0xC98 2`, from `hb_measure`, which shows only standard axioms since 1.1). English: "a homebrew timing routine, run on the processor model from its own bytes, classifies …"; say what is not covered (the NMI wait loop, the `rts`). Register the new theorems in `T/Axioms.lean` | — | `H/Correctness/ProgramReasoning.lean`, `M/Hoare/Examples/Homebrew.lean`, `P/Hoare/Examples/Homebrew.lean`, `P/Specs/ProgramReasoning.lean`, `T/Axioms.lean` | wt | done (2026-12-17) |
| R.2 | VA-3 and the `interrupt_wiring` line of VA-6, English only: `sprite_memory_copy` says "while no other memory copy is in progress, the sample channel is not playing a sample, and reset is not asserted" (the Lean hypothesis `DmcIdle`); `interrupt_wiring` says only what `∃ m, cpuPre n = m.ppuDot` gives (the processor's view is taken after some whole number of picture-chip dots). The Lean is unchanged; task 4.3 and 4.1 still strengthen it later | — | `H/Correctness/Console.lean` | wt | done (2026-12-17) |
| R.3 | VA-4: make `release.yml` publish even when SDL3 is unusable: build `nes-play` only when a link test passes, or drop the best-effort step from the release and keep it in CI; never let that step fail the job. Add a `workflow_dispatch` trigger with a `tag` input so the human can re-run it for `v0.1.0-poc.5` without moving the tag. RELEASE.txt gains the `--version` line and the `$AB` note from `SRC/packaging/*/README.txt`. Verify the YAML with `gh workflow view`. Then (Q7 answered yes) dispatch it for `v0.1.0-poc.5` with `gh workflow run release.yml -f tag=v0.1.0-poc.5`, wait for the run with `gh run watch`, and report the run URL and the assets of the published release; a failed run is a task `R.cK` | — | `.github/workflows/release.yml` | new | split (into R.3a, R.3b) |
| R.3a | The workflow part of R.3: make `release.yml` publish even when SDL3 is unusable (build `nes-play` only when a link test passes, or drop it from the release; never let that step fail the job), add a `tag` input to `workflow_dispatch` that the jobs check out and publish to, and add the `--version` line and the `$AB` note to RELEASE.txt. Check the YAML parses | — | `.github/workflows/release.yml` | new | done (2026-12-17) |
| R.3b | The dispatch part of R.3 (Q7 answered yes), by the orchestrator after R.3a is pushed: `gh workflow run release.yml --ref phase-R-veriapps-review -f tag=v0.1.0-poc.5`, watch the run, record the run URL and the release's assets; a failed run is a task `R.cK` | R.3a | — | solo | done (2026-12-17) |
| R.4 | VA-5 (D10, default of Q5): one category "Privacy & Security" instead of "Security" and "Privacy": folder `H/PrivacyAndSecurity/` with the two existing Security topics, `make_specs_csv.py` maps the folder to the category label "Privacy & Security", `AGENTS.md`, the category README and `CLAUDE.md`'s shared-file list updated; the `Challenge` tree and `Test/Axioms.lean` follow. If Q5 is answered "write Privacy specs" instead, state them from the save-state codec (a save file holds the console state and nothing else: `serialize` is a function of the state, `parse ∘ serialize` is the identity) and the loader (loading a game file reads nothing but that file's bytes), and keep both folders | — | `H/Security/` → `H/PrivacyAndSecurity/`, `SRC/TOOLS/make_specs_csv.py`, `AGENTS.md`, `CLAUDE.md`, `SRC/LEAN/SPEC/Challenge/`, `T/Axioms.lean` | wt | done (2026-12-17) |
| R.5 | VA-11, VA-12 (CLI only, not emulator behaviour): `--bench` builds `benchMem` inside `bench` so the memory is uniquely referenced, and prints what it measures ("instruction-level model, flat memory"); `nes run` refuses two output options that resolve to the same file, and a repeated option is an error (`--png given twice`). Verify by running the built binary; record the before/after bench numbers in the task report | — | `SRC/LEAN/CODE/Main.lean` | wt | done (2026-12-17) |
| R.6 | VA-6 (eight specs; `interrupt_wiring` is in R.2), VA-7, VA-8, English only, decision D7: narrow each docstring to what its Lean proves (name the model or function where the Lean is about one: "in the instruction-level model", "on flat memory with the interrupt lines idle", "in the noise generator's long mode", "when no sprite-memory copy overlaps"), cut every docstring to three sentences, replace Lean identifiers and jargon by plain words, and make `cartridge_reads` and `cartridge_reads_stay_in_bounds` say different things (the first: which byte; the second: that it is inside the ROM). Where the Correctness README already records the gap, cite it in the docstring's last sentence. Regenerate `specs.csv` and diff it to see every change | — | `H/Stability/MemoryBounds.lean`, `H/Stability/SoundLevels.lean`, `H/Correctness/Processor.lean`, `H/Correctness/Interrupts.lean`, `H/Correctness/Picture.lean`, `H/Correctness/Sound.lean`, `H/Correctness/Cartridges.lean` | wt | done (2026-12-17) |
| R.7 | VA-10, VA-13: a copy of `lean-toolchain` at the repository root (same line as `SRC/LEAN/lean-toolchain`; CI diffs the two); a README section "What is verified" with a figure in the shape of the VeriApps guide's Figure 1 (the Lean engine `Nes.stepCycle` and the specs on the verified side; `Main.lean`, the players and the OS on the other) and the three kinds of trust (proved, true by construction, not covered); a README and packaging-README list of two or three freely licensed homebrew games with their licences and where to get them, no files vendored (`SRC/scripts/fetch-testdata.sh` already names sources). The root documents stay where `CLAUDE.md` expects them (D11) | — | `lean-toolchain` (new, root), `.github/workflows/ci.yml`, `README.md`, `SRC/packaging/linux/README.txt`, `SRC/packaging/macos/README.txt`, `SRC/packaging/windows/README.txt` | new | done (2026-12-17) |
| R.8 | VA-9 (Q6 answered: rename), decision D12: rename every PRIMARY spec whose name is a topic noun to a name that says what is promised (`failed_command_changes_nothing` style; the guide's rule C.3.1), keeping the 12 that already do. First write the mapping old → new, with a one-line reason each, into the "Response" section of `REVIEW/veriapps-2026-12-17.md`, then apply it everywhere a name occurs: the `def` in `H/`, the `theorem` in `P/Specs/`, the Parts namespaces `NesSpec.Parts.<name>.*`, `T/Axioms.lean`, `SRC/LEAN/SPEC/Challenge/`, the category READMEs, `REVIEW/statements.md` S-block titles (add "(was `<old>`)"), and the ledger's task texts for phases 3 to 7 (add "(now `<new>`)" after each old name). Docstrings do not change here. Regenerate `specs.csv` and the spec graph; guard 2 must report every new name. Runs last because it touches every spec file | R.1, R.2, R.4, R.6 | `H/**/*.lean`, `P/Specs/*.lean`, `T/Axioms.lean`, `SRC/LEAN/SPEC/Challenge/`, `REVIEW/statements.md`, `REVIEW/veriapps-2026-12-17.md`, `PROGRESS.md` (phase 3–7 task texts only) | wt | done (2026-12-17) |
| R.c1 | Release run 50071672211 (R.3b) published Linux, macOS Intel and Windows but cancelled macOS arm64: "The configuration 'macos-14-arm64-us-default' is not supported". Move the arm64 job to `macos-15` and dispatch again | R.3a | `.github/workflows/release.yml` | solo | done (2026-12-17) |
| R.9 | Phase close: the "Response" section of `REVIEW/veriapps-2026-12-17.md` (one line per VA-1 to VA-13), regenerate `specs.csv` and the spec graph, READMEs, registry, build, tests, guards 1 to 4, exit criterion | R.1–R.8 | generated and summarising files, `REVIEW/veriapps-2026-12-17.md` | solo | done (2026-12-17) |

Exit criterion checked: [x] (2026-12-17: release `v0.1.0-poc.5` has Linux, macOS arm64, macOS Intel and Windows assets from run 50076541205; Response section written; build 458 jobs, `lake test` PASS, guards 1 to 4 pass; `#print axioms` standard for the phase's new theorems; `nes --version` prints `nes-lean 0.1.0-poc.5`)

Notes for R.9 (wave 7): the Correctness README's "Proved here" lines (20 and 21 at least) and the Stability README still quote the old English of the specs R.2 and R.6 narrowed: regenerate them from `specs.csv`. Open obligations to add (R.6): a late NMI into an ordinary interrupt (not BRK) is proved only at the address-choice level (`nmi_hijack`); the console never passes the processor-write or sprite-copy flag to the sample channel's stall function (`sample_channel`); the noise generator's short mode is not proved; Stability: the `sound_levels_in_range` bound is about the exact formula, not the 16-bit mixer. Correctness README line for `example_programs` (R.1): the getTVSystem parts are triples over the routine's bytes (`hb_region`), from `hb_measure`; the NMI wait, the NMI and the `rts` are not covered. Response lines: VA-2 → R.1 `821b65f`; VA-3 → R.2 `3e7498c`; VA-5 → R.4 `7ae5f0c`; VA-6 to VA-8 → R.6 `066384d` (and R.2 for `interrupt_wiring`). Wave 8: VA-4 → R.3a `3f10edc`, R.c1 and release run 50071672211 (Linux, macOS Intel, Windows published; arm64 re-dispatched); VA-9 → R.8 `bed5200` (31 renamed, D14); VA-10, VA-13 → R.7 (wave 8 commit); VA-11 → R.5 `a46a4cc` (partly: label and unique memory; the JSR copy is Q9); VA-12 → R.5 `a46a4cc`. The README figure counts 40 specs (2 + 2 + 36); recount at R.9.

## Phase 3 — Processor and interrupts on the clocked core
`REVIEW_PLAN.md` section 5, row 3. Exit: specs S05, S06, S07, S09 to S15 contain the parts `REVIEW_PLAN.md` section 4.1 lists, with matching English (`core_runs_microStep` may fall under rule R7); `lake test` compares the 31 reference cases with the fetched SingleStepTests files and passes; build, test and guards pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 3.1 | S07: add `T_CPU_2_rol`, `T_CPU_2_ror` to `arithmetic_is_correct`. S06, S10: English of `reference_test_cases` (now `recorded_processor_tests_pass`) and `instruction_timing_table` (now `instruction_cycle_counts_match_formula`) as their S-blocks say | — | `H/Correctness/Processor.lean`, `P/Cpu/AluRotate.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-17) |
| 3.2 | S09: add `T_CPU_3_jam_bytes`, `_halt_uop`, `_pos_inv`, `_halt_jam`, `_halt_does` to `instruction_decoding` (now `instruction_bytes_decode_as_documented`). English says the reference is the repository's opcode table and names its source | — | `H/Correctness/Processor.lean`, `P/Cpu/DecodeHalt.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-17) |
| 3.3 | S11, G2: add `T_CPU_5_resolve_zp`, `_resolve_rel`, `_step_branch_pc`, `_micro_zp`, `_micro_abs`, `_micro_branch` and the secondary `T_CPU_5_pageCross` to `addressing_and_cycles` (now `addresses_and_cycle_counts_as_documented`) | — | `H/Correctness/Processor.lean`, `P/Cpu/AddressingParts.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-17) |
| 3.4 | S12: add `T_CPU_6_pha_pla_core` to `stack_push_pull` (now `stack_pull_returns_pushed_byte`) | — | `H/Correctness/Processor.lean`, `P/Cpu/StackCore.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-17) |
| 3.5 | S05, G2: add `core_runs_microStep`, `T_SYS_4_cpu_projection` and `runFrame_steps` to `cycle_model_matches_instruction_model`. English: "in the cycle model and in the clocked core the console runs, on flat memory with the interrupt lines idle"; it says that cartridge and device memory are not flat memory. Hard part (rule R7): prove per instruction class, reusing the `T_REF_1` class structure | 1.3, 1.4 | `H/Correctness/Processor.lean`, `P/Cpu/Refinement/CoreRuns.lean` (new), `P/Specs/Processor.lean` | wt | done (2026-12-17) |
| 3.6 | S13: add `T_CPU_7_irq_masked_any`, `T_CPU_7_irq_masked_console`, `runFrame_steps` to `interrupt_masking` (now `masked_interrupt_requests_never_taken`). English adds "with no request already latched" | 1.4 | `H/Correctness/Interrupts.lean`, `P/Cpu/InterruptsMasking.lean` (new), `P/Specs/Interrupts.lean` | wt | done (2026-12-17) |
| 3.7 | S14: add `T_CPU_7_hijack_irq` (from `lat_irq_from`) and the secondaries `T_CPU_7_hijack`, `_hijack_mid`, `_brk`, `_entry` to `nmi_hijack` (now `pending_nmi_takes_over_interrupt_vector`). English: an NMI in cycles 1 to 4 takes over; in cycles 5 to 7 the original handler starts and the NMI stays pending | — | `H/Correctness/Interrupts.lean`, `P/Cpu/InterruptsHijackIrq.lean` (new), `P/Specs/Interrupts.lean` | wt | done (2026-12-17) |
| 3.8 | S15: add `T_CPU_7_nmi_held`, `T_CPU_7_nmi_held_console`, `T_CPU_7_nmi_latency_edge`, `runFrame_steps` to `nmi_latency` (now `nmi_stays_pending_until_served`). English: pending until its vector is fetched; bounded service unless the processor stops on a JAM instruction; the console form assumes no reset and no memory copy | 1.4 | `H/Correctness/Interrupts.lean`, `P/Cpu/NmiHeld.lean` (new), `P/Specs/Interrupts.lean` | wt | done (2026-12-17) |
| 3.9 | S06, C4: a test in `lake test` that reads the fetched SingleStepTests files and checks that each of the 31 embedded cases equals the record it cites (the first of its file; for BNE the first taken, page-crossing one) | — | `T/ReferenceCases.lean` (new), `T/Main.lean` | wt | done (2026-12-17) |
| 3.11 | G2 (from 3.5): `cycle_model_matches_instruction_model` and `interrupt_lines_wired_as_on_console` both conjoin the statement of `T_SYS_4_cpu_projection` (3.5 copied it into a part of its own). Make it one SECONDARY spec `NesSpec.T_SYS_4_cpu_projection` in `S/InterruptWiring.lean` (or the file the existing interrupt-wiring secondaries use), proved by `@Nes.System.Proofs.T_SYS_4_cpu_projection`, and conjoin that secondary in both primaries in place of the two part copies. No statement changes | 3.5 | `S/InterruptWiring.lean`, `H/Correctness/Console.lean`, `H/Correctness/Processor.lean`, `P/Specs/Console.lean`, `P/Specs/Processor.lean`, the secondary's proof file in `P/Specs/` | wt | done (2026-12-17) |
| 3.10 | Phase close | 3.1–3.9, 3.11 | generated and summarising files | solo | done (2026-12-17) |

Exit criterion checked: [x] (2026-12-17: every part `REVIEW_PLAN.md` section 4.1 lists for S05, S07, S09, S11 to S15 is conjoined in its primary (checked by script), S06 and S10 English rewritten; `lake test` PASS with `reference cases: 31/31 match upstream`; build 474 jobs, guards 1 to 4 pass; `#print axioms` standard for the 22 phase 3 theorems and primaries checked; every PRIMARY description at most three sentences)

Notes for 3.10 (wave 10): Correctness README — remove the open obligation "the clocked core the console runs executes each instruction as `microStep` does" (proved by 3.5 for all 256 opcodes, no R7 split); add that `arithmetic_is_correct` pins both rotates exactly (`T_CPU_2_rol`, `T_CPU_2_ror`), that `masked_interrupt_requests_never_taken` holds for any line schedule and inside the console but not for a request already latched at the start, and that `lake test` now checks the 31 embedded cases against the upstream SingleStepTests records (3.9). Regenerate the "Proved here" lines from `specs.csv`. Wave 11: replace the open obligation "a late NMI into an ordinary interrupt (not BRK)" by "NMI hijack at console level: the BRK and IRQ hijack and late cases are proved for the processor core on flat memory only; an IRQ sequence that starts with an NMI already pending in the core is covered only at the address-choice level" (3.7); add that `stack_pull_returns_pushed_byte`'s clocked-core part is on flat memory, not the console's bus (3.4); add that the whole cycle-level branch sequence equals `step` through `T_REF_1_branch`, not through the new branch parts (3.3). Wave 12: `nmi_stays_pending_until_served` is now proved at core level for any line schedule (held until the vector fetch) and inside the console (no reset, no sprite copy, no sample fetch); still open: an NMI edge arriving during an NMI or reset sequence, the bounded-service form inside the console (flat memory only), and a pending NMI through the vector-fetch cycle itself (3.8).

## Phase 4 — Console and picture
`REVIEW_PLAN.md` section 5, row 4. Exit: specs S16 to S22 and S26 to S29 contain the parts `REVIEW_PLAN.md` section 4.1 lists, with matching English; build, test and guards pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 4.1 | S16: add `T_SYS_1_dots` (from `stepCycle_pos`) and `runFrame_steps` to `clocks_and_frames` (now `clocks_stay_in_step_and_count_frames`). S17, S20: English of `save_states` (now `save_then_load_restores_state`) and `interrupt_wiring` (now `interrupt_lines_wired_as_on_console`) as their S-blocks say | 1.4 | `H/Correctness/Console.lean`, `P/System/ClockDots.lean` (new), `P/Specs/Console.lean` | wt | done (2026-12-17) |
| 4.2 | S18, G8, C1 (D1): remove `T_REF_4_replay` and `T_REF_4_script_state` from `replay` (now `runs_are_determined_by_inputs`); add `runScript_eq_runFrames` and `T_REF_4_inputs_applied`. English: two runs with the same first k inputs give the same first k fingerprints, and a script run is the frame-by-frame run with each frame's input applied; no "recorded" | — | `H/Correctness/Console.lean`, `P/System/Determinism.lean`, `P/Specs/Console.lean` | wt | done (2026-12-17) |
| 4.3 | S19: state `sprite_memory_copy` (now `sprite_copy_finishes_in_513_or_514_cycles`) as its S-block does (the pause ends, sprite memory is written from OAMADDR, `DmcIdle` afterwards) with `runFrame_steps`. English as the S-block's "Written:", including "the sample channel is not playing a sample" | 1.4 | `H/Correctness/Console.lean`, `P/System/DmaPause.lean` (new), `P/Specs/Console.lean` | wt | done (2026-12-17) |
| 4.4 | S21, G7: add `controllers_bus`, `controllers_step`, `controllers_step_write`, `runFrame_steps` and the two `controller_writes` conjuncts to `controllers` (now `controller_reads_return_buttons_in_order`) | 1.4 | `H/Correctness/Console.lean`, `P/Input/ControllerBus.lean` (new), `P/Specs/Console.lean` | wt | done (2026-12-17) |
| 4.5 | S22: add the eight `T_BUS_1_*` bus parts and `T_BUS_1_fourScreen_as_vertical` to `mirrored_addresses` (now `memory_map_mirrors_as_on_console`). English as the S-block's "Written:", including the four-screen sentence | — | `H/Correctness/Console.lean`, `P/Bus/MirroringBus.lean` (new), `P/Specs/Console.lean` | wt | done (2026-12-17) |
| 4.6 | S26, S28: define `dots` (n steps of `Ppu.dot`) in the Model; add the four `T_PPU_1_*_dot` parts to `frame_timing` (now `frames_have_console_timing`) and `T_PPU_5_nmi_at_vblank_dot`, `T_PPU_5_suppress_dot`, `T_PPU_5_enable_exact` to `frame_end_interrupt` (now `frame_end_interrupt_fires_as_on_chip`). English as the S-blocks' "Written:" | — | `H/Correctness/Picture.lean`, `M/Ppu/Dots.lean` (new), `P/Ppu/TimingDot.lean` (new), `P/Specs/Picture.lean` | wt | done (2026-12-17) |
| 4.7 | S27: add `nes_cpuRead_2007`, `T_SYS_4_step_cpu`, `runFrame_steps` to `video_memory_reads` (now `video_memory_reads_behave_as_on_chip`). English lists what is not modelled (the increment during rendering, greyscale on palette reads) | 1.4 | `H/Correctness/Picture.lean`, `P/Ppu/DataBus.lean` (new), `P/Specs/Picture.lean` | wt | done (2026-12-17) |
| 4.8 | S29: `T_PPU_3_ppuDot` has four non-standard axioms, from `advance_lt` (`P/Ppu/Shifter.lean`), `packEval_status` (`P/Ppu/Sprite0.lean`), `or_hi5` and `evEq_ppuDot` (`P/Ppu/StaticFrameSpr.lean`): re-prove those four without `bv_decide`, statements unchanged. Move `run` from `P/Ppu/Shifter.lean` to the Model; conjoin `T_PPU_3_ppuDot` to `sprite_selection` (now `sprite_search_picks_first_eight_on_line`) (S-block). English: "on each visible line with rendering enabled"; sprite evaluation always starts at sprite 0 | — | `H/Correctness/Picture.lean`, `M/Ppu/Run.lean` (new), `P/Ppu/Shifter.lean`, `P/Ppu/Sprite0.lean`, `P/Ppu/StaticFrameSpr.lean`, `P/Specs/Picture.lean` | wt | done (2026-12-17) |
| 4.9 | Phase close | 4.1–4.8 | generated and summarising files | solo | todo |

Exit criterion checked: [ ]

Notes for 4.9 (wave 14): Correctness README — regenerate the "Proved here" lines from `specs.csv`; remove `T_PPU_3_ppuDot` and `T_PPU_4_never_outside` from the "Proved with `bv_decide`, not counted" list (4.8 re-proved `advance_lt`, `packEval_status`, `or_hi5`, `evEq_ppuDot` without it; `T_PPU_6`, `T_PPU_6_pixel` and the other picture lemmas still use it); add to what is not modelled: sprite evaluation always starts at sprite 0 (the real chip starts at OAMADDR); the `_dot` frame parts assume no processor access during the frame; controller reads state only bit 0 (bits 1 to 7, open bus, are not stated), and reads during a sprite copy or sample fetch are not covered (4.4); the CLI's `--input` parsing is open until phase 7 (G7, S18). Wave 15: add to what is not modelled: `$2007` reads — the address increment during rendering and greyscale masking of palette reads (4.7); four-screen cartridges are mapped as vertical mirroring (`T_BUS_1_fourScreen_as_vertical`, D7, Q2; 4.5); save and load are library functions, no shipped program saves or loads (4.1); a sample fetch during the sprite copy is not modelled (4.3).

## Phase 5 — Sound and example programs
`REVIEW_PLAN.md` section 5, row 5. Exit: specs S04, S30 to S33 and S35 contain the parts `REVIEW_PLAN.md` section 4.1 lists, with matching English (`sample_error` may fall under rule R7); build, test and guards pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 5.1 | S04, C5: add `sample_formula` (now `mixing_function_never_overflows`), `sample_wiring` (now `output_sample_mixes_all_five_channels`), `T_APU_2_pulseTable_err`, `T_APU_2_tndTable_err` to `sound_levels_in_range`. English adds that the mixer the emulator runs saturates and never wraps | 1.6 | `H/Stability/SoundLevels.lean`, `P/Specs/SoundLevels.lean` | wt | todo |
| 5.2 | S33: add `runtime_tables` (now `emulator_mixing_tables_hold_documented_levels`), `sample_formula` (now `mixing_function_never_overflows`), `sample_monotone`, `sample_wiring` (now `output_sample_mixes_all_five_channels`), `sample_error` to `mixing` (now `mixing_levels_follow_documented_formula`). English as the S-block's "Written:". `sample_error` is a hard part (rule R7) | 1.6 | `H/Correctness/Sound.lean`, `P/Apu/MixSampleOrder.lean` (new), `P/Specs/Sound.lean` | wt | todo |
| 5.3 | S30, G3: add `T_APU_3_stall_used`, `stall_console`, `stall_waits_on_write`, `request_rule`, `runFrame_steps`, `dmc_halt_condition`, `sample_bytes_in_order` to `sample_channel` (now `sample_channel_reads_its_length_then_stops`). English: 3 or 4 cycles outside sprite-memory copies; the overlap with a sprite copy is not modelled | 1.4 | `H/Correctness/Sound.lean`, `P/System/DmcStall.lean` (new), `P/Specs/Sound.lean` | wt | todo |
| 5.4 | S31: add `write_bits`, `units_clocked`, `console_registers` to `frame_sequencer` (now `frame_sequencer_clocks_on_documented_cycles`). English as the S-block's "Written:", and: a `$4015` read on the cycle the interrupt is set clears it | — | `H/Correctness/Sound.lean`, `P/Apu/FrameCounterBus.lean` (new), `P/Specs/Sound.lean` | wt | todo |
| 5.5 | S32, G6: add `length_load`, `length_dec`, `envelope_clock`, `sweep_silences`, `channel_negate_mode`, `noise_uses_mode`, `sweep_up` to `tone_and_noise_channels` (now `tone_and_noise_units_behave_as_documented`). English as the S-block's "Written:" ("in its long mode") | — | `H/Correctness/Sound.lean`, `P/Apu/UnitsParts.lean` (new), `P/Specs/Sound.lean` | wt | todo |
| 5.6 | S35, C2 (D3): move `hb_code`, `hb_inv`, `hb_cnt` to the Model; replace the three `hb_classify_*` parts of `example_programs` (now `example_programs_are_correct`) by `hb_region 0xA93 0`, `hb_region 0xBCE 1`, `hb_region 0xC98 2` (from `hb_measure`, which must show only standard axioms after 1.1). English as the S-block's "Written:" | 1.1 | `H/Correctness/ProgramReasoning.lean`, `M/Hoare/Examples/Homebrew.lean`, `P/Hoare/Examples/Homebrew.lean`, `P/Specs/ProgramReasoning.lean` | wt | split (into R.1) |
| 5.7 | Phase close | 5.1–5.6 | generated and summarising files | solo | todo |

Exit criterion checked: [ ]

## Phase 6 — Claims and close-out
`REVIEW_PLAN.md` section 5, row 6. Exit: README claim H1 is reworded; `REVIEW/response.md` has one line for each of S01 to S35, G1 to G9, H1 to H5 and C1 to C5, giving the theorem or the README entry that answers it; guard 2 reports every spec in `specs.csv`; build, test and guards pass.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 6.1 | Check R2's three suspicions (`REVIEW_PLAN.md` section 4.2). Correct the `nes run --help` sentence about where a frame ends if it is wrong. Report the other two with evidence; do not change emulator behaviour | — | `SRC/LEAN/CODE/Main.lean` | wt | todo |
| 6.2 | G5: add fixed-bank layout parts for MMC1, UxROM and AxROM to `cartridge_reads` (now `cartridge_reads_return_original_bytes`), in the style of `nrom_prg_linear` | 2.7 | `H/Correctness/Cartridges.lean`, `P/Cart/Layouts.lean`, `P/Specs/Cartridges.lean` | wt | todo |
| 6.3 | C4, rule R5: go through every PRIMARY docstring that says "as on the real chip", "as on the real console" or "as documented"; make each name the documented behaviour it means and what is not modelled. Docstrings only | 2.7, 3.10, 4.9, 5.7 | `H/**/*.lean` (docstrings) | wt | todo |
| 6.4 | H1: reword the README's first sentence and add a short section saying what is proved (about which functions), what is tested, and what is neither | 5.7 | `README.md` | new | todo |
| 6.5 | `REVIEW/response.md`: one line per finding, with the theorem or README entry that answers it, or "deferred" with the reason | 6.1–6.4 | `REVIEW/response.md` (new) | new | todo |
| 6.6 | Phase close | 6.1–6.5 | generated and summarising files | solo | todo |

Exit criterion checked: [ ]

## Phase 7 — The picture and the outputs (outside the loop's scope)
`REVIEW_PLAN.md` section 6. Not started by the loop: extend `Loop scope` to run it.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 7.1 | G6: re-prove the still-frame theorem `T_PPU_6` and what it needs without `bv_decide` (split by file before starting), then state it as a PRIMARY spec | 4.9 | `P/Ppu/Shifter.lean`, `P/Ppu/StaticFrameBg.lean`, `P/Ppu/StaticFrameSpr.lean`, `P/Ppu/Sprite0.lean`, `P/Ppu/StaticFrame.lean` | wt | todo |
| 7.2 | G7: make the CLI loop and the players' session importable by SPEC; state `--input` parsing and the reset key | 6.6 | `SRC/LEAN/lakefile.lean`, `SRC/LEAN/CODE/Main.lean`, `SRC/LEAN/CODE/Play/Core.lean` | wt | todo |
| 7.3 | G6: specs for the outputs: the downsampler saturates, the WAV and image encoders, the frame hash, the triangle channel | 6.6 | `H/Correctness/Output.lean` (new), `P/Frontend/` (new) | wt | todo |
| 7.4 | G9: unofficial opcodes, a third consecutive `$2007` read, save files from another board | 6.6 | to be set when split | wt | todo |

Exit criterion checked: [ ]

## Gotchas (append-only; read before every wave, pasted into every brief)
* [axioms] To see what a theorem still depends on: a file with `import PROOF.NesProofs` and `#print axioms <full name>`, run with `lake env lean <file>` in `SRC/LEAN` (under a second once the build exists).
* [build] A cold `lake build` is 434 jobs and takes about 5 minutes on the development Mac. A worktree whose `SRC/LEAN/.lake` was copied from the main checkout (`cp -Rc`) is up to date at once (checked 2026-12-14).
* [build] The repository root still holds an old `.lake/` and `testdata/` from before the `SRC/LEAN` layout. `lake test` reads `SRC/LEAN/testdata`: move the old folder there or run `bash SRC/scripts/fetch-testdata.sh`.
* [ci] Guard 1 greps comments and docstrings too. Do not write the banned tactic names in prose under `SRC/LEAN/CODE`, `SPEC` or `PROOF`.
* [review] The Lean blocks in `REVIEW/statements.md` lost their indentation, and their proofs are not in this repository.
* [spec] `SRC/TOOLS/make_specs_csv.py` finds a PRIMARY spec by the exact shape `/--PRIMARY SPEC`, the English, `-/`, then `def <name> : Prop` on the next line. `SRC/TOOLS/SpecGraph.lean` follows a proof of the form `:= @Nes.….<theorem>`.
* [lean] Checking all 65 536 `UInt16` values with `decide +kernel` is impractical. Use `toNat` and `omega` with private `Nat`-level simp lemmas. Exhaustive `decide +kernel` over one or two `UInt8` arguments is fine.
* [lean] `omega` does not see through `UInt8`/`UInt16` atoms: work on `toNat`. Plain `decide` gets stuck on `Rat`; `decide +kernel` works.
* [proofs] To keep a theorem on the standard axioms, prove a flag fact by `decide` over the 256 status bytes instead of using the `State.flags_set*` lemmas (until task 1.1 is done).
* [lean] A `let` in a theorem statement has caused whnf timeouts and a kernel "deep recursion". Inline the expression in the statement.
* [lean] Parallel proof files in one namespace must not share top-level helper names; they clash only at the umbrella import. Prefix helpers per file or make them `private`.
* [lean] `rfl` or `apply` on a goal containing `uops ms.op` hits max recursion: `dsimp only`, then `refine` with explicit arguments.
* [lean] Do not wrap a line schedule such as `hjNmiFrom j (fun _ => irq)` in an `abbrev`; checking `runSched 7 …` against it unfolds `runSched` and times out.
* [proofs] In multi-cycle `Core` runs do not unfold `IntState.sampleCycle`; use the field lemmas (`sc_nmiPending`, `vf_fst`, `boundary_cpu`, `boundary_pos`).
* [proofs] System theorems about the CPU inside the console assume `dmcBusy = false` and no sprite copy; theorems about the sprite copy assume `DmcIdle`, which includes `bytesRemaining = 0`.
* [shell] macOS `sed -E` has no `\b`; use `perl -pi -e`.
* [git] Fetch and compare with the remote before every push; the human may merge or restack on GitHub between waves.
* [agents] Worktrees made by the Agent tool's `isolation: "worktree"` are cut from `origin/HEAD` (`main`, `359e024`), not from the current phase branch. Every `wt` brief must say: first `git merge --ff-only <phase branch>` (the worktree is clean), and check that `REVIEW/` exists.
* [agents] A worktree's `SRC/LEAN/testdata` symlink (to the main checkout's test data) shows as untracked: `.gitignore` matches only the directory form. Never `git add -A` in a worktree; `rm` the symlink before `git worktree remove`.
* [agents] Parallel subagents share the session scratchpad: give each a per-task subfolder.
* [build] Test data now lives in `SRC/LEAN/testdata` in the main checkout (moved from the root 2026-12-14, both repositories at their pins). `lake test` takes about 10 minutes; after a CODE change `lake build` is about 448 jobs.
* [spec] Until a primary uses a bridge (D5), `spec_graph_md.py` prints "placement does not match the graph" for it and exits 1, but still writes the whole `DEPENDENCIES.md`. That is expected in phase 1; it must be clean after phase 2.
* [proofs] Task 1.1 is done: the `State.flags_set*` lemmas and the `ofLoHi` lemmas are now on the standard axioms and may be used freely. `T_CPU_6_stack_page` still has a `bv_decide` axiom, through `stackAddr_eq_add` in `P/Cpu/Stack.lean` (no spec uses it).
* [lean] `Nat.shiftLeft_add_eq_or_of_lt (b < 2^i) a : a <<< i + b = a <<< i ||| b` turns byte packing into addition; after `simp` with `UInt16.toNat_shiftLeft` the shift shows as `(8 : UInt16).toNat % 16`: rewrite it with `rfl`.
* [lean] Quantify a flag lemma over `Bool` instead of a second byte (`∀ p, ∀ z n : Bool`): 1 024 cases for `decide` instead of 65 536. `decide +kernel` over two `UInt8` arguments takes about 10 s.
* [lean] `if_true`/`if_false` are deprecated in this toolchain: use `↓reduceIte` in `simp only`.
* [lean] In `mixSample`, `unfold` then `dsimp only` then `rw` keeps the `toUSize` index terms; `simp` leaves `% 256` terms that `omega` cannot use. `PROOF.NesProofs.Apu.Mixer` does not import `CODE.Nes.Apu.Apu`.
* [lean] `decide +kernel` over `(List.range 4096).all (fun n => f n.toUInt16)` checks every 12-bit `UInt16` in seconds; bring the result back to `x` with `have e : x.toNat.toUInt16 = x := UInt16.ofNat_toNat` (a direct `rw` does not match).
* [lean] No Mathlib: `not_not` is missing; `(· hx)` builds the `¬¬` proof.
* [lean] `decide +kernel` on `Flags.ofByte (fast.nz p r) = …` over two bytes times out in the kernel; first reduce `r` to its zero bit and bit 7 (two `Bool`s): about 1 s.
* [build] `P/Cpu/AluStd.lean` checks ADC over two bytes and the carry by `decide +kernel` (about 100 s): every rebuild of that file pays it.
* [cart] Reusable `iNES` header lemmas for task 2.6 are in `P/Cart/Ines.lean`, namespace `Nes.Cart`: `ines_join_byte_nibble`, `ines_join_nibbles`, `ines_join_nibbles8`, `ines_toUInt8_toUInt16`, `ines_nibble{0,1,2}_lt`, `ines_pack_nibbles`, `ines_byte6`, `ines_byte7`, `decode_encode`.
* [proofs] `ClassRefines c` (in `M/Cpu/Refinement/Classes.lean`) is `microStep s m = step s m` for a running processor whose next opcode is in class `c`; `T_REF_1_jsr` has no condition (the old English's JSR condition was stale).
* [lean] `Cart.cpuWrite` has an `optParam` `cyc`: `rw [Cart.cpuWrite_rom]` matches only with every argument given explicitly.
* [lean] After `split` on `match n.cpuRead a with | (m, v) => …`, `dsimp only` turns the match into `.1`/`.2` projections; then rewrite with a lemma about `(n.cpuRead a).1.cart`. `stepCycle_eq` and `body` in `P/System/Clock.lean` are the way into `stepCycle`.
* [cart] MMC1 `getReg` with an index of 4 or more reads `prg`: "no other register changes" needs `j < 4`. Reusable: `Nes.System.Proofs.CartridgeKept.cartKept_{key,stepCycle,runCycles,runFrame}` (the console keeps the cartridge's ROM and kind).
* [usage] One four-agent wave used 10 to 15% of the 5-hour window; a two-agent wave about 4%. Near the gate, run a smaller wave rather than hit the hard limit mid-wave.
* [proofs] `runFrame` is `runFrame.go fuel n.frame n` by definition; `Nes.runCycles (j+1) n = Nes.runCycles j n.stepCycle` is `rfl`; `Nes.runFrameAudio_fst` exists in CODE.
* [cart] Confirmed R2's 24 KB CNROM finding. The mask for three banks is 2, so no bank-select write reaches bank 1. The initial bank is 0. The modulo offset proof covers every graphics size, independently of bank reachability. See the Correctness README (D7).
* [cart] `valid_files_load` separates parsing an extended header, recovering both byte slices and selecting a supported mapper. No R7 exception was needed.
* [spec] `SPEC/Challenge/Definitions/` holds generated copies of the spec files, docstrings included: after any spec or docstring change, run `python3 SRC/TOOLS/make_specs_csv.py > specs.csv` and then `python3 SRC/TOOLS/make_challenge.py` (it reads the root `specs.csv`).
* [spec] Category labels ("Privacy & Security") are for display only; tools build Lean module names from the `SPECS_FOR_HUMANS/<Folder>` path (R.4 changed `make_challenge.py` to do so).
* [spec] Run `spec_graph_md.py` on `SPEC/dependencies.json` in place: it finds spec files relative to the json's own directory, and a copy elsewhere shows every file as "?".
* [build] A docstring-only change to an `H/` group file still rebuilds every proof file that imports it (about 7 minutes in a worktree).
* [proofs] `hb_region cnt r` (in `M/Hoare/Examples/Homebrew.lean`) is the getTVSystem triple from $C5AC to $C5BE; `Nes.Hoare.Examples.hb_region_{ntsc,pal,dendy}` prove it from `hb_measure`. The `hb_classify_*` lemmas stay in the registry but are no longer spec parts.
* [hardware] `Clock.cpuOdd` is the parity of the cycle about to run; for the $4014 write state it is the write cycle's parity (513 cycles, 514 on an odd write cycle).

* [ci] PyYAML is not installed on the development Mac: check workflow YAML with `ruby -ryaml -e 'YAML.load_file(...)'`. GitHub retired the `macos-13` image; the Intel Mac runner is `macos-15-intel`.
* [ci] A `workflow_dispatch` run uses the workflow file at the `--ref` it is dispatched on, so a workflow change must be pushed before it is dispatched; `release.yml` checks out and publishes `inputs.tag`, not the ref.
* [lean] A closed top-level term (`def benchMem := …`) is compiled to a persistent constant whose first write copies it; even inside a function the compiler hoists it out again. `@[never_extract, noinline] def mk… (_ : Unit)` keeps it per call.
* [perf] The JSR case of `Nes.Cpu.exec` (`C/Cpu/Isa.lean`) reads the target's low byte from the old memory after the two pushes, which keeps `m` shared: every JSR copies the 64 KiB array (`lean_inc_ref` in `Isa.c`). Reading it before the pushes gave `--bench` 60x instead of 0.67x (experiment, not committed; Q9).
* [spec] Three old spec names (`replay`, `controllers`, `mixing`) are ordinary English words: rename only code shapes (`NesSpec.`, `NesSpec.Parts.`, `NesProofs.`, `^theorem `) and backticked names, never whole words in prose.
* [docs] Game licences: `pineight.com/nes/` states only a site-wide content licence; Thwaite and Concentration Room are GPL-3.0-or-later per their GitHub READMEs (`pinobatch/thwaite-nes`, `pinobatch/croom-nes`); nes15 is BSD-style (its LICENSE in the test data).
* [proofs] `core_runs_microStep` (`P/Cpu/Refinement/CoreRuns.lean`) is proved for all 256 opcodes at once through the invariant `CoreRuns.Good` (detectors at `IntState.init`, nothing pending, `vec = $FFFE`, kind `none` or `brk`): with idle lines one core cycle is `MicroState.complete`, and every micro-program has 1 to 7 micro-ops (`decide +kernel` over `Fin 256`).
* [lean] `refine ⟨rfl, ?_⟩` on `ms.advance.op = ms.op` hits max recursion (it unfolds `uops`): use `simp only [advance]`. Unfold `Core.complete` with `unfold Core.complete` then `extract_lets …`, not `simp [Core.complete]`. Keep `IntState.init` out of simp sets; use `boundary_init`, `vf_init_brk`.
* [tests] `Test/ReferenceCases.lean` reads the 31 cases from the spec at compile time (`reference_cases%` walks the `∧` chain of `recorded_processor_tests_pass` and the parts' docstrings, which cite `Case "<name>", nes6502/v1/<op>.json`): keep that citation shape in the part docstrings. BNE is record 29 (`"d0 c6 5d"`, the first taken across a page).
* [lean] In a `Lean.Elab` module `State` is ambiguous (`Meta.State`, `Term.State`): write `Nes.Cpu.State`. A `ToExpr` value built from a `Prop` fails: annotate `: Bool`. `rec` is a keyword.
* [spec] `T_SYS_4_cpu_projection` is a part of `interrupt_lines_wired_as_on_console`, not a wrapped theorem: using it adds a graph edge only to `T_SYS_4_step_cpu`. Two primaries conjoining one statement should share a SECONDARY spec (task 3.11).
* [lean] A `decide +kernel` table lemma over `decodeFin` states its fact about `decodeFin ⟨_, op.toNat_lt⟩`: give the `have` the type with `decode (m.read s.pc)` and it is accepted by defeq; `simp`/`rw` with the `decodeFin` form does not fire. State table facts on `uopTable.get i` and instantiate at `⟨op.toNat, op.toNat_lt⟩` for `uops op`.
* [lean] `rfl` on `uops 0x48` hits the recursion limit; `decide +kernel` works. Do not `simp` through `Core.runCycles 7` in one go (the goal grows to about 1 MB): compute the first cycles by lemmas, then `CoreRuns.runCycles_good` reduces the rest to the micro-machine.
* [lean] `rw [lemma _ m rfl hi]` fixes metavariables from `hi` before rewriting and can bind the wrong state: pass `(by exact hi)` or use `simp only` with conditional lemmas. In a multi-line `{ ms with … }`, one field per line without commas avoids a parse error.
* [docs] Spec English must not cite a source the repository does not record: `Decode.lean` documents only that its cycle counts were checked against SingleStepTests `nes6502/v1`.
* [lean] `if_pos`/`if_neg` are deprecated in this toolchain: use `ite_eq_left`/`ite_eq_right`. On `Core.complete` after `unfold Core.complete; extract_lets`, `by_cases` on the vector-fetch condition, then `generalize hvf : c.ints.vectorFetch kind = p; obtain ⟨vec, st⟩ := p`, gets past the inner match. `lean_multi_attempt` mangles multi-line snippets: edit the file instead.
* [spec] Promoting a theorem to a SECONDARY spec (`:= @Nes.….thm`) adds a graph edge from every proof that uses that theorem, including primaries the task did not touch (3.11: `masked_interrupt_requests_never_taken` now uses `T_SYS_4_cpu_projection`).
* [docs] Subagents' new English can exceed VA-7's three sentences: count sentences in `specs.csv` at integration.
* [proofs] `bv_decide` can be removed from bit-packing lemmas: go to `toBitVec`, then `BitVec.eq_of_getLsbD_eq`, split the bit index into concrete values with `omega`, and close each case with `simp only` and the `getLsbD`/`setWidth`/shift lemmas (shifts via `BitVec.shiftLeft_eq'`, `BitVec.ushiftRight_eq'`). `UInt8.and_or_distrib_right` does not exist; use `BitVec.and_or_distrib_right` through `toBitVec`.
* [lean] Bit 0 of a merged byte: `toBitVec`, `ext i`, `simp` with `getElem_and/or/not`, then `generalize (UInt8.toBitVec 1)[i] = c; cases c <;> simp`; a `rw` of `(1 : UInt8).toBitVec` fails ("motive is not type correct").
* [lean] `simp only [dots]` on a large `dots rd pr 89338 s` hits max recursion: split with `dots (m+n) s = dots n (dots m s)` and `dots 1 s = Nes.Ppu.dot s` (by `rfl`). To rewrite an `if` whose condition is about a `{ s with … }` inside `render`, `generalize` the intermediate state first. Give `omega` a `UInt16` literal's value with `have : (240 : UInt16).toNat = 240 := rfl`.
* [lean] To reach `pads`/`cycleData` after one clock step: `unfold Nes.latchReset; split <;> exact ⟨rfl, rfl⟩` shows the pre-access machine keeps `pads` and `busOp`; then `generalize` it and `rw` its `busOp` before unfolding `cpuCycle`/`busAccess`.
* [docs] Subagent English sometimes claims what other code does ("the frame runner used by `nes run`"): check every sentence against the conjoined Lean at integration.
* [lean] A spec part that restates code matching on Nat literals (`match a.toNat % 8 with …`) gets its own auxiliary match: after `rw`, close with `rfl` (rewrite `(a &&& 7).toNat` with `toNat_and_7` first). Under a `have rd := …` binder in `Nes.cpuRead`, `rw` fails: use `simp only [h]` with a ∀-lemma. `simp only [Nes.cpuRead, h, ↓reduceIte]` already turns `x = x` conjuncts into `True`: add `and_self, implies_true`.
* [proofs] `stepCycle_dma` already returns `DmcIdle` for the next state: carrying it through `dma_run`'s induction is a three-line private copy (`P/System/DmaPause.lean`). `stepCycle_pos` closes the inlined three-dots statement directly.
## Decisions and deviations from the design document
* D1 (2026-12-14) — `replay`: the parts `T_REF_4_replay` (an equation `x = x`) and `T_REF_4_script_state` (true of any runner) are removed in task 4.2 and replaced by `runScript_eq_runFrames` and `T_REF_4_inputs_applied`. Reason: R1 and R2 show both are trivial.
* D2 (2026-12-14) — `cartridge_reads_stay_in_bounds`: the six parts that are `Fin.isLt` (`mapperState_prgOffset_lt`, `mapperState_chrOffset_lt`, `cnrom_prgOffset_lt`, `cnrom_chrOffset_lt`, `mmc3_prgOffset_lt`, `mmc3_chrOffset_lt`) are removed in task 2.2 and replaced by statements about the read functions. Reason: they hold for any implementation.
* D3 (2026-12-14) — `example_programs`: the three `hb_classify_*` parts are replaced in task 5.6 by triples about the routine's bytes. Reason: they evaluate a Lean function, not the 6502 routine.
* D4 (2026-12-14) — `cycle_model_matches_instruction_model`: the part `T_REF_1_of_classes` (which assumes every class refines) is replaced in task 1.3 by the unconditional statement, which is stronger.
* D5 (2026-12-14) — The shared bridges of tasks 1.4 to 1.6 are stated as SECONDARY specs in phase 1, before a primary uses them. Until phase 2 the spec graph shows them as roots.
* D6 (2026-12-14) — Apart from D1 to D4, every existing part of a primary stays, including parts about reference functions (`tick`, `mix`, `evalLine`, `regWrite`). The reviews' new parts are added to them.
* D7 (2026-12-14) — Where the emulator differs from hardware, the English is narrowed and the difference is listed in the category README. No emulator behaviour changes in phases 1 to 6.
* D8 (2026-12-14) — The ledger of the M0–M7 build was moved to `PROGRESS-M0-M7.md` so that this file can be the `/next-wave` ledger.
* D9 (2026-12-15) — Phase 2 uses `cart_bus` and `runFrame_steps` as planned in D5. The graph still classifies `runtime_tables`, `sample_formula` and `sample_wiring` as roots. They are PRIMARY in Correctness/Sound until task 5.2 uses them in `mixing`, when they should return to SECONDARY.
* D10 (2026-12-17) — The VeriApps review of 17 December (`REVIEW/veriapps-2026-12-17.md`) is answered by a priority phase R that runs before phase 3, on its own branch and PR from `main`. Task 5.6 moves to R.1. The Minor spec findings whose Lean is strengthened in phases 3 to 5 get their English narrowed now (D7) and keep their later tasks. Decided by the human on 2026-12-17.
* D11 (2026-12-17) — Guideline G1 (root holds only configuration) is not followed for `AGENTS.md`, `CLAUDE.md`, `PLAN.md`, `PROGRESS*.md`, `REVIEW_PLAN.md` and `REVIEW/`: the loop and the agents read them at the root. Recorded as a known Minor deviation; `lean-toolchain` is copied to the root instead (R.7).
* D12 (2026-12-17) — Spec names become promises (guide C.3.1) in task R.8, after every other spec task of phase R, with the old → new mapping recorded in `REVIEW/veriapps-2026-12-17.md`. The certificate is re-issued for the new names when the phase ships. Decided by the human (Q6).
* D13 (2026-12-17) — R.3 is split into R.3a (the workflow edit, a subagent) and R.3b (the dispatch, by the orchestrator): a `workflow_dispatch` run uses the workflow file at the ref it is dispatched on, so the edit must be committed and pushed on the phase branch first, and only the orchestrator pushes. R.8's ledger edits (the "(now `<new>`)" notes in phases 3 to 7) are applied by the orchestrator from R.8's mapping, since only the orchestrator writes the ledger.
* D14 (2026-12-17) — R.8 renamed 31 PRIMARY specs and kept 9 names, not 28 and 12 as VA-9 and the task said: read strictly, 31 of the 40 names are topic nouns (the 40 names were the same at the review's commit). The mapping with reasons is the "Response" section of `REVIEW/veriapps-2026-12-17.md`; the phase 3–7 task texts carry "(now `<new>`)" notes. `REVIEW_PLAN.md` keeps the old names (it is the design document of record).

## Blocked / questions for the human
* Q1 — Pull requests #19 to #22 (macOS release, changelog, `SPEC/Challenge.lean`) were merged into `veriapps/standard-layout`, not `main`. Default: the loop works from `main`. Once `SPEC/Challenge.lean` is on `main`, each phase close must also regenerate it.
* Q2 — Code or English where the emulator differs from hardware (S22 four-screen, S23 CNROM sizes that are not a power of two, S25 MMC3A, S27, S29, S30, S31)? Default: English (D7). Rejecting four-screen and odd CNROM files at load is the cheap code alternative.
* Q3 — Evidence for the browser claims H4 and H5: reword only (default), or add a CI step that loads the built site in a headless browser (a new dependency)?
* Q4 — `T/Axioms.lean` still allows `bv_decide` for the registry. Default: unchanged until phase 7.
* Q5 — VA-5: merge Security and Privacy into one category "Privacy & Security", or write Privacy specs? **Answered 2026-12-17: merge** (task R.4).
* Q6 — VA-9: rename the 28 topic-noun spec names to promises, although the names on the certificate and in `specs.csv` change? **Answered 2026-12-17: rename** (task R.8, decision D12).
* Q7 — VA-4: after R.3 lands, may the loop dispatch `release.yml` for `v0.1.0-poc.5`? **Answered 2026-12-17: yes** (in task R.3).
* Q8 — Store side: VA-1 (both certificate pages 404 on VeriLib), STORE-1/2/3 (listing copy) and VAL-4 (package summary). **Answered 2026-12-17: nothing to do in the repository**; the human handles verilib.org and veriapps.org. R.9's Response lines for these say "store side".
* Q9 — VA-11: `--bench` is now labelled and its memory uniquely referenced (R.5), but it reaches only 0.67x real time because the JSR case of `Nes.Cpu.exec` reads memory after its pushes and so copies the 64 KiB memory on every JSR. Reordering that one read (same value) gave about 60x in an experiment. It is a CODE change (D7: no behaviour change, but proofs that unfold `exec`'s JSR case may need touching). Default: leave the code as is in phase R and add a task to phase 3 (processor) if the human agrees.

## Log (append-only; one line per integrated wave)
* 2026-12-14 — wave 0 (phase 0, PR #23): 0.1–0.4 done; baseline on `359e024`: `lake build` green (434 jobs), guards 1 to 4 pass, `lake test` not run (no test data in `SRC/LEAN/testdata`); commit "wave 0: ledger — plan for answering the three spec reviews"
* 2026-12-14 — phase 0 milestone: PR #23 marked ready for review
* 2026-12-14 — wave 1 (phase 1, PR #24): 1.1, 1.4, 1.5, 1.6, 1.8 done; none returned; build (448 jobs), `lake test` and guards 1 to 4 pass; commit "wave 1: 1.1 1.4 1.5 1.6 1.8 — bit and flag lemmas off bv_decide, three shared bridges, README H3–H5"
* 2026-12-14 — wave 2 (phase 1, PR #24): 1.2, 1.3, 1.7 done; none returned; build, `lake test` and guards 1 to 4 pass; `specs.csv` now 36 primaries; commit "wave 2: 1.2 1.3 1.7 — ADC/SBC spec, branches and unconditional T-REF-1, parse_serialize off bv_decide"
* 2026-12-14 — wave 3 (phase 1, PR #24): 1.9 done (registry +10 theorems, Correctness/Security/Stability READMEs); exit criterion verified: build 450 jobs, `lake test` PASS, guards 1 to 4, `#print axioms` standard for all seven names, no `ClassRefines` hypothesis, H3–H5 gone; commit "wave 3: 1.9 — phase 1 close"
* 2026-12-14 — wave 4 (phase 2, PR #25): 2.1, 2.4 done (two tasks only, 5-hour window at 91%); none returned; build (452 jobs), `lake test` and guards 1 to 4 pass; commit "wave 4: 2.1 2.4 — loader rejects bad files, console keeps the cartridge, MMC1 frame and timing parts"
* 2026-12-15 — wave 5 (phase 2, PR #25) completed 2.2, 2.3, 2.5 and 2.6. D2 applied, 24 KB CNROM limitation confirmed, Sharp MMC3 transitions and 10-dot threshold checked. Proved `valid_files_load` in full.
* 2026-12-15 — phase 2 close (2.7). All seven Phase 2 guarantees use only the standard axioms. Regenerated graph and CSV (40 PRIMARY, 31 SECONDARY, D9), updated READMEs and registry. Build passed (458 jobs), `lake test` passed with the existing three MMC3A/MMC6 and two DMA exclusions, and guards 1–4 passed.
* 2026-12-17 — phase R opened (planning, no wave): PRs #24 and #25 merged; `main` at `6181798` tagged `v0.1.0-poc.5` (#28 CLI fixes, #29 palette); the VeriApps review of 17 December is in `REVIEW/veriapps-2026-12-17.md` and phase R has tasks R.1–R.8 (D10, D11, Q5–Q8); build 458 jobs, `lake test` PASS, guards 1 to 4 pass on `6181798`.
* 2026-12-17 — wave 7 (phase R, PR #30): R.1, R.2, R.4, R.6 done (usage gate skipped by the human's `no-gates`; weekly all-models was at 95%); none returned; `specs.csv`, `SPEC/Challenge/` and `SPEC/DEPENDENCIES.md` regenerated; build 458 jobs, `lake test` PASS (152 s), guards 1 to 4 pass; `#print axioms` standard for `hb_region_{ntsc,pal,dendy}` and `example_programs`; commit "wave 7: R.1 R.2 R.4 R.6 — example_programs on the routine's bytes, Privacy & Security, docstrings narrowed"
* 2026-12-17 — wave 8 (phase R, PR #30): R.3a, R.5, R.7, R.8 done, R.3b dispatched (run 50071672211: Linux, macOS Intel and Windows assets published; macOS arm64 cancelled because `macos-14` is no longer supported, fixed by R.c1); none returned; 31 specs renamed (D14); Q9 (JSR copies memory) added; build 458 jobs, `lake test` PASS (150 s), guards 1 to 4 pass, `nes --version` prints `nes-lean 0.1.0-poc.5`; commit "wave 8: R.3a R.5 R.7 R.8 R.c1 — release publishes, CLI checks outputs, What is verified, specs named as promises"
* 2026-12-17 — wave 9 (phase R, PR #30): R.9 done (solo), R.3b done (run 50076541205 published the macOS arm64 asset on `macos-15`; the release has all four platforms); Response section with one line per VA finding; category READMEs regenerated from `specs.csv` and four open obligations added; exit criterion checked; commit "wave 9: R.9 — phase R close"
* 2026-12-17 — wave 10 (phase 3, PR #31): 3.1, 3.5, 3.6, 3.9 done (usage gate skipped, `no-gates`); none returned; `core_runs_microStep` proved for all 256 opcodes (no R7 split); 3.11 added (shared `T_SYS_4_cpu_projection` becomes a SECONDARY spec); build 464 jobs, `lake test` PASS (191 s) with `reference cases: 31/31 match upstream`, guards 1 to 4 pass, `#print axioms` standard for every new theorem; commit "wave 10: 3.1 3.5 3.6 3.9 — clocked core runs microStep, rotates, masking any lines, reference cases tested"
* 2026-12-17 — phase R milestone: PR #30 marked ready for review (CI green on `73f6887`; a cancelled run listed on #30 was PR #31's, superseded by its own next push)
* 2026-12-17 — wave 11 (phase 3, PR #31): 3.2, 3.3, 3.4, 3.7 done (usage gate skipped, `no-gates`); none returned, nothing under R7; one unverified source claim ("follows the NESdev wiki") dropped from 3.2's English; build 472 jobs, `lake test` PASS (152 s) with `reference cases: 31/31 match upstream`, guards 1 to 4 pass, `#print axioms` standard; commit "wave 11: 3.2 3.3 3.4 3.7 — JAM and halt, addressing, PHA/PLA on the core, NMI hijack on IRQ"
* 2026-12-17 — wave 12 (phase 3, PR #31): 3.8, 3.11 done (usage gate skipped, `no-gates`; two tasks only, phase 4 left for its own branch); none returned; 3.8's English cut from four sentences to three at integration; build 474 jobs, `lake test` PASS (151 s) with `reference cases: 31/31 match upstream`, guards 1 to 4 pass, `#print axioms` standard; commit "wave 12: 3.8 3.11 — NMI held until served, shared console projection"
* 2026-12-17 — wave 13 (phase 3, PR #31): 3.10 done (solo): Correctness README brought up to date (spec lines from `specs.csv`; open obligations for the console bus, NMI hijack and service at console level, a latched masked request, the branch sequence; the reference-case test); exit criterion checked; commit "wave 13: 3.10 — phase 3 close"; PR #31 awaiting CI before it is marked ready
* 2026-12-17 — wave 14 (phase 4, PR #32): 4.2, 4.4, 4.6, 4.8 done (usage gate skipped, `no-gates`); none returned, nothing under R7; D1 applied (two trivial `replay` parts removed); `T_PPU_3_ppuDot` and `T_PPU_4_never_outside` no longer use `bv_decide`; two descriptions narrowed at integration (`d2f74da`); build 482 jobs, `lake test` PASS (152 s) with `reference cases: 31/31 match upstream`, guards 1 to 4 pass, `#print axioms` standard; commit "wave 14: 4.2 4.4 4.6 4.8 — replay per D1, controllers on the bus, per-dot timing, sprite search without bv_decide"
* 2026-12-17 — phase 3 milestone: PR #31 marked ready for review (CI green on `912ecac`, push and pull_request runs)
* 2026-12-17 — wave 15 (phase 4, PR #32): 4.1, 4.3, 4.5, 4.7 done (usage gate skipped, `no-gates`); none returned, nothing under R7; build 490 jobs, `lake test` PASS (150 s) with `reference cases: 31/31 match upstream`, guards 1 to 4 pass, `#print axioms` standard; commit "wave 15: 4.1 4.3 4.5 4.7 — three dots per cycle, sprite copy leaves the sample channel idle, mirrors on the bus, $2007 on the console"
