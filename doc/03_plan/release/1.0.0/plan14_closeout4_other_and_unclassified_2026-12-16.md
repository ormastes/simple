# Simple release/1.0.0 — Closeout Plan 4: Other and Unclassified Execution Register (Plan 14)

**Baseline Snapshot:** `origin/release/1.0.0` @ `6bcef3485fe89ca4de571de7e47c8166236903c3` (Dec 16, 2026, 14:47 KST), rebased cleanly across merged Wave 1 PR `#17930` (`61e62a80aa59`), Wave 2 PR `#17976` (`18c7d0972162`), and Wave 3 (`0ba26bfbc130` / PR #3).
**Scope:** All **22 bugs** in Closeout Plan 4 ("Other and unclassified": 21 unphased + 1 phase-tagged).
**Acceptance Policy:** [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md) (§9 & §10) and `src/lib/common/database/tracking_taxonomy.spl`.
**Pre-Merge Review Process:** Headless `claude --model fable` hit the account quota limit (`You've reached your Fable limit`); per `.claude/skills/spipe.md:513`, every wave completed high-effort pre-merge review via `claude --model opus --effort high` (`COUNTS: P0=0 P1=0` / `VERDICT: LAND` on Waves 1, 2, and 3) plus Carbon planner review on Wave 1.

---

## 1. Execution Invariants & Option B Reconciliation

1. **Frozen Paths Untouched:** Zero edits to `doc/08_tracking/bug/bug_db.sdn` or `config/check/frozen_migrated_sources.sdn` (`src/os`, `src/app/scv`, `src/app/llm_caret`, `src/app/orchestrator`, `src/app/devhub`, `src/app/dev_server`, `src/app/browser`, `src/app/ide`, `src/app/office`, `src/app/office_cli`, `src/app/nvim_plugin`, `src/lib/nogc_async_mut/payment`).
2. **Official Pure-Simple Host Runtime:** Windows `x86_64` unit/reproducer/prevention specs ran sequentially (`MAX_JOBS=1`/`2`) against `bin/release/x86_64-pc-windows-msvc/simple.exe` (`rc-1.0.0-rc.71`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`). Items requiring rebuilt post-`rc.71` Stage-2/4 binaries, unshipped CI Phase-4 producers, unavailable macOS signing entitlements, SimpleOS hardware/QEMU runs, or owner-gated repo-split / seed-deprecation decisions remain honestly `fix-implemented-verification-pending` or `open` with `bug_blockers` rows.
3. **PR `#17820` Option B Reconciliation (`windows_stage4_compiler_backfill_capsule_missing_2026-12-15`):** Preserved upstream `2c7cc4f24a4b` Option B consumer architecture (`stage4_compiler_backfill_archive_file("windows") == Ok("libsimple_compiler_backfill.a")`, `stage4_compiler_backfill_object_format("windows") == Ok("coff-mingw")`, `stage4_compiler_backfill_needs_merge("coff-mingw") == false`, merge-free `llvm_stage4_windows_backfill_capsule`) without re-introducing Option A `ld -r`.

---

## 2. Complete 22-Bug Closeout Register

### Outcome Totals (22 Bugs)
- **`closed` (`fixed`, verified on `rc.71` / host toolchain): 7 bugs** (5 in Wave 1 PR `#17930`, 1 in Wave 2 PR `#17976`, 1 in Wave 3)
- **`fix-implemented-verification-pending` (`waiting_verify` with unit/C receipts + honest `bug_blockers`): 10 bugs** (2 in Wave 1, 5 in Wave 2, 3 in Wave 3)
- **`open` (blocked / owner-ruling / frozen, full Tracking v2 + contract specs): 5 bugs** (all in Wave 3)

| # | Wave / PR | Bug ID | Sev | Final Status | Reproducer & Prevention Specs / Evidence |
|---|---|---|---|---|---|
| 1 | W1 (`#17930`) | `windows_runtime_c_compile_spawn_fails_past_four_jobs_2026-12-16` | P2 | `closed` | `test/01_unit/lib/windows_redirected_blocked_scopes_spec.spl` (2/2), `windows_redirected_past_four_jobs_prevention_spec.spl` (2/2, 6 C units + stale `.scope` reclaim), cacheless `SIMPLE_RT_OBJ_CACHE=0` `native-build --threads 4` (`89/89` objs); cites upstream `8354382cca86`. |
| 2 | W1 (`#17930`) | `windows_runtime_c_cmd_fallback_quoting_hides_compiler_error_2026-12-16` | P2 | `closed` | `test/01_unit/compiler/backend/runtime_c_cmd_fallback_quoting_spec.spl` (4/4), `runtime_c_cmd_fallback_live_capture_prevention_spec.spl` (1/1); cites upstream `8354382cca86`. |
| 3 | W1 (`#17930`) | `stage2_parser_rejects_tuple_if_val_interpreter_control_2026-12-15` | P2 | `closed` | `test/01_unit/compiler/10.frontend/stage2_parser_interpreter_control_if_val_repro_spec.spl` (3/3), `selfhost_backend_if_val_parse_prevention_spec.spl` (2/2) + `if_val_pattern_policy.spl`; cites upstream `a3f25c44605`. |
| 4 | W1 (`#17930`) | `stage2_interp_unbound_rt_coverage_enabled_2026-12-14` | P2 | `closed` | `test/01_unit/compiler/backend/interpreter_run_abi_coverage_enabled_repro_spec.spl` (2/2), `interpreter_run_abi_owner_and_coverage_prevention_spec.spl` (3/3) + `@unsafe` wrappers in `sffi/coverage.spl`. |
| 5 | W1 (`#17930`) | `struct_param_mutation_semantics_2026-07-03` | P3 | `closed` | `test/01_unit/compiler/semantics/struct_class_param_value_ref_repro_spec.spl` (2/2), `struct_param_mutation_decision_prevention_spec.spl` (2/2), `check-plain-param-mutation-ratchet.shs` (`0 new`). |
| 6 | W1 (`#17930`) | `stage2_interp_mut_field_place_arg_lost_update_2026-12-15` | P2 | `fix-implemented-verification-pending` | `interpreter_place_args.spl` + `interpreter_calls.spl`; `interpreter_mut_field_place_arg_repro_spec.spl` (2/2), `interpreter_mut_field_place_arg_prevention_spec.spl` (3/3); awaits rebuilt Stage-2 full 445-module `me_field_mut.spl` run. |
| 7 | W1 (`#17930`) | `stage2_interp_unbound_rt_allocation_owner_identity_2026-12-14` | P3 | `fix-implemented-verification-pending` | `interpreter_run_abi.spl` arm + `interpreter_run_abi_owner_and_coverage_prevention_spec.spl` (3/3); `rc.71` host C symbol returns `nil`, so `interpreter_backend_frame_scope_push_spec.spl` (`all_required_routes`) awaits rebuilt Stage-2/RC binary. |
| 8 | W2 (`#17976`) | `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16` | P2 | `closed` | Preserved upstream `closed`/`fixed` (`--max-consecutive-budget-exceeded 3`), Perl syntax + live spike check, `rss_watchdog_consecutive_overrun_{repro,prevention}_spec.spl` (2/2 + 2/2). |
| 9 | W2 (`#17976`) | `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16` | P1 | `fix-implemented-verification-pending` | `tree-rss-policy.shs --selftest` (133/133), `phase-default-build-mode-file-test.shs` (21/21), `windows-verification-file-worker-policy-test.shs` PASS, `windows_phase2_one_thread_file_obj_{repro,prevention}_spec.spl` (2/2 + 2/2); awaits live Windows Phase-2 run. |
| 10 | W2 (`#17976`) | `selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16` | P2 | `fix-implemented-verification-pending` | `spipe_expect_strip_policy.spl` + `test_runner_execute.spl`; `standalone_smf_expect_syntax_{repro,prevention}_spec.spl` (3/3 + 1/1), `test_runner_spipe_expect_helper_spec.spl` (1/1); awaits rebuilt `test --mode native`. |
| 11 | W2 (`#17976`) | `selfhosted_interpreter_array_builtin_methods_unresolved_2026-12-16` | P1 | `fix-implemented-verification-pending` | `array_builtin_method_policy.spl` + `interpreter_control.spl` + `call_method_eval.spl`; `interpreter_array_length_at_{repro,prevention}_spec.spl` (2/2 + 1/1); awaits rebuilt Stage-2/4 debug CLI. |
| 12 | W2 (`#17976`) | `receiver_copy_write_warning_gaps_2026-12-15` | P3 | `fix-implemented-verification-pending` | `receiver_copy_write.spl` + `hir_lowering` (`mut` params, `self.f.inc()`, bare `self`, `tldr`); `receiver_copy_write_warning_gaps_{repro,prevention}_spec.spl` (4/4 + 2/2); awaits rebuilt HIR compile check. |
| 13 | W2 (`#17976`) | `windows_path_duality_native_vs_shell_tmp_2026-09-18` | P3 | `fix-implemented-verification-pending` | Preserved upstream history; `win_long_path_tmp_duality_selfcheck.c` (LLVM `clang.exe` compile + run PASS), `windows_path_duality_tmp_{repro,prevention}_spec.spl` (1/1 + 1/1); awaits rebuilt CLI verification. |
| 14 | W3 (this PR) | `2026-12-16_mcp_run_main_spl_triggers_scv_source_closure_build_multi_gb_rss` | P2 | `closed` | Hardened `bin/simple_mcp_server.cmd` (`--probe` `rc=0`/`127`/`2`, `.sha256` sidecar + `SCV` root isolation), benchmarked `tools-76.1` `simple_mcp_server.exe` (189 tools, JSON-RPC PASS), `mcp_win32_wrapper_{repro,prevention}_spec.spl` (2/2 + 2/2). |
| 15 | W3 (this PR) | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | P1 | `fix-implemented-verification-pending` | `runtime_process_observation_v4_win32_impl.h` (`#include <time.h>`, `JobObjectBasicProcessIdList` rundown gate + `IsProcessInJob` guard) + `OwnedCwdPinV4.pin` (`host_path_canonical`); `clang` & `mingw-clang` 15/15 C stress PASS; 3 `.spl` specs (6/6); awaits rebuilt Windows Stage-2 HIR warmup pool. |
| 16 | W3 (this PR) | `windows_stage4_compiler_backfill_capsule_missing_2026-12-15` | P1 | `fix-implemented-verification-pending` | Reconciled with upstream PR `#17820` (`2c7cc4f24a4b`) Option B COFF consumer; `windows_stage4_compiler_backfill_{reproducer,prevention}_spec.spl` (3/3 + 1/1, live `clang`+`llvm-ar`+`llvm-nm`); awaits Windows CI Stage-4 backfill producer artifact. |
| 17 | W3 (this PR) | `selfhost_plain_fn_receiver_not_value_copy_2026-12-15` | P2 | `fix-implemented-verification-pending` | `interpreter_places.spl` local value-copy store + updated walker/copyback specs + `selfhost_plain_fn_receiver_{reproducer,prevention}_spec.spl` (1/1 + 2/2); awaits pure-Simple Stage-2/4 native+interpreter backend verification. |
| 18 | W3 (this PR) | `seed_push_tail_and_byval_aliases_2026-12-13` | P2 | `open` | Blocked/deferred (`stored_array_values.rs:168` intentional seed legacy semantics; Stage-2 fixed); `seed_push_tail_and_byval_aliases_{reproducer,prevention}_spec.spl` (2/2 + 2/2). |
| 19 | W3 (this PR) | `seed_closure_captured_struct_field_replacement_not_visible_2026-12-16` | P3 | `open` | Blocked (`needs_owner_ruling` on Rust seed JIT capture semantics vs 2026-09-27 by-value capture decision); `seed_closure_captured_struct_field_replacement_{reproducer,prevention}_spec.spl` (1/1 + 1/1). |
| 20 | W3 (this PR) | `trace32_tools_src_app_symlink_coupling_scv_admission_2026_12_16` | P2 | `open` | Blocked (`blk_repo_split_cohort_2b_trace32`, owner WAIT decision 2026-12-16; `src/app/scv` frozen); `trace32_src_app_symlink_coupling_contract_spec.spl` (3/3). |
| 21 | W3 (this PR) | `macos_full_cli_gui_admission_process_proof_2026-07-27` | P3 | `open` | Migrated `bugs` -> `bugs_active`; blocked (`blk_macos_es_entitlement_host`, `com.apple.developer.endpoint-security.client` host unavailable); `macos_gui_es_admission_contract_spec.spl` (2/2). |
| 22 | W3 (this PR) | `simpleos_http_ssh_capability_manifest_unwired_2026-08-21` | P3 | `open` | Blocked (`blk_simpleos_live_http_ssh_proof`, `src/os` frozen; awaits live SimpleOS QEMU + hardware H1/H2/TLS/SSH/SFTP receipts); `http_server_capability_manifest_contract_spec.spl` (2/2). |

---

## 3. Merged DB Shard Recount (`sh scripts/check/bug-db-shard.shs count` after PR #17930, #17976 & Wave 3)

| Severity | `closed` | `fixed` | `fix-implemented-verification-pending` | `verification_pending` | `open` | `blocked` | `deferred` | `in_progress` | `wontfix` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Important` | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `P0` | 36 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| `P1` | 648 | 0 | 15 | 164 | 19 | 0 | 1 | 0 | 7 |
| `P2` | 1060 | 7 | 13 | 282 | 62 | 2 | 2 | 1 | 28 |
| `P3` | 1007 | 3 | 5 | 106 | 113 | 7 | 1 | 0 | 62 |
| `P4` | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

(`bug-db-shard.shs check`: `3005` shard(s) checked, `0` offenders; `check-sdn-crc32-sealed.shs --range HEAD~2..HEAD`: `0` stale.)
