# Carbon Parallel Bootstrap & Bug-Fix Execution Plan on `release/1.0.0` (Linux `x86_64`)

**Date:** 2026-12-25  
**Target Branch:** `release/1.0.0` (starting from `b3722b5299`)  
**Host Environment:** Linux `x86_64`, 32 CPUs, 183 GiB RAM, Clang/LLD 23.1.9, Rust 1.100.0-nightly  
**Bootstrap Producer:** Pure-Simple `rc-1.0.0-rc.85` (`simple-runtime`, `source_revision=03cbe1003403ce6e593daaace6904a69b4501503`) + freshly compiled `release/1.0.0` `libsimple_runtime.a` (`lto=off`, `runtime-symbol-table`) + freshly compiled `release/1.0.0` Rust seed (`simple-driver --features llvm`)

---

## Goals & Carbon Lane Decomposition

Each lane operates in a dedicated disposable git worktree branched from `origin/release/1.0.0`, with zero overlapping file ownership. The coordinator serves as single merge owner, re-verifying Carbon pack versions (`scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`), SDN seals, bug-close evidence, and exact-head diffs (`P0=0`, `P1=0`) before landing each PR into `release/1.0.0`.

| Lane | Scope & Owned Files | Primary Targets |
|------|---------------------|-----------------|
| **Lane B** (`wt-rel100-bootstrap`) | Full Linux `x86_64` Phase 3 (`P3a -> P3b`) + Phase 4 (`P4a` debug/xray/dynlibs/sanity -> `P4b` release/dynlibs/Stage-5 tools + slim-core acceptance) | Execute `scripts/bootstrap/build-phase3-phase4.shs --phase=all --threads=16`, diagnose/fix/land every P3/P4 blocker encountered, then verify & close P3/P4-gated bugs (`native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24`, `stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22`, `cfg_false_keeps_declaration_behind_attribute_2026-12-24`, `seed_llvm_imported_return_type_lost_2026-12-25`, and eligible `verification_pending` rows). |
| **Lane S1** (`wt-rel100-carbon-gate`) | `scripts/build/build-carbon-libs.shs`, `test/01_unit/scripts/carbon_gate_residual_gaps_*_spec.spl`, this Carbon plan | Close all 4 residual Carbon version gate bugs: `carbon_gate_base_row_awk_status_unchecked_2026-12-23` (P2), `carbon_gate_full_tmpdir_empty_file_list_2026-12-23` (P2), `carbon_gate_signal_error_line_in_redirected_file_2026-12-23` (P4), `carbon_gate_selftest_count_text_stale_2026-12-23` (P4). |
| **Lane S2** (`wt-rel100-sdk-launcher`) | `src/lib/{nogc_sync_mut,nogc_async_mut,gc_async_mut}/package/{build,dist}.spl` | Fix & close SDK packaging bug `package_library_launchers_fail_through_symlink_2026-12-25` (P3): unify symlink-safe POSIX launcher text matching `scripts/release/write-package-launcher.shs` with live reproducer + prevention specs. |
| **Lane C1** (`wt-rel100-compiler-p1`) | `src/compiler_rust/parser/**`, `src/compiler/50.mir/**` | Fix & verify `if_val_and_condition_binds_truth_value_2026-12-25` (P1 Rust seed parser parity with self-hosted `parse_bound_value`) and `dotq_match_arm_value_compiled_reads_true_2026-12-24` (P1 MIR lowering of `.?` as match-arm / branch value). |
| **Lane C2 / L1** (`wt-rel100-compiler-lib`) | `src/compiler/**`, `src/lib/**`, `src/runtime/**` | Triage, fix, and land remaining high-impact compiler/stdlib/runtime bugs (`ctor_misspelt_argument_name_dropped_in_silence_2026-12-24`, `array_fill_differs_by_lane_2026-12-25`, `child_process_inherits_http_server_sockets_2026-12-23`, `target_host_functions_return_constants_2026-12-23`, and any P3/P4 compiler/lib regressions surfaced during bootstrap). |
| **Lane E1** (`wt-rel100-easy-p3`) | `src/app/test_runner_new/test_runner_single.spl`, `scripts/check/check-text-len-unit-mix.shs`, `test/**` | Parallel easy checkable P3/P4 fixes while P3/P4 builds run: `test_single_file_results_line_hides_child_error_2026-12-25`, `text_len_gate_misses_removed_row_of_untouched_file_2026-12-25`, `term_emulator_spec_backspace_escape_is_no_escape_2026-12-25`, and follow-up P3/P4 spec & script bugs. |

---

## Carbon Verification & Landing Gates (Mandatory Per PR)

1. `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` (bump & reseal `config/build/carbon_lib_packs.sdn` when any public pack surface changes).
2. `sh scripts/audit/direct-env-runtime-guard.shs --staged` and `sh scripts/audit/compiler-sync-io-audit.shs --check`.
3. `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD`.
4. `sh scripts/check/check-sdn-crc32-sealed.shs` (strictly one `.xxh3_*.csm` per `.sdn` after `reseal-sdn-crc32.shs`).
5. `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD` (distinct passing `reproducer=` and `prevention=` `*_spec.spl` files for every closed bug) and `sh scripts/check/check-bug-status-consistency.shs`.
6. `test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0`.
7. Exact-head diff review (`gh pr diff <n>`, zero P0/P1 findings) and `--admin --merge --match-head-commit <sha>` landing onto `release/1.0.0`, followed by remote branch and scratch worktree cleanup.
