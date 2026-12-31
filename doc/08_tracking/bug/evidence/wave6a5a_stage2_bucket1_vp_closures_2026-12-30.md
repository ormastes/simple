# Wave 6A-5a — Bucket 1 Stage-2 `verification_pending` Verification and Closure Evidence (2026-12-30)

## Environment and Compiler Identity

- **Host:** `linux-x86_64`
- **Base Checkout (`origin/release/1.0.0`):** `0d5fe8f9a9c1793c438846f33e23d01a6c9e53cf`
- **Managed Stage-2 Compiler (`S2`, `stage=stage2`):** `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
  - **Source SHA:** `6092edd06d1c694e8d178b9288e4bdf03f578e97`
  - **Binary SHA256:** `e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`
  - **Provenance Receipt:** `stage2-provenance: pure-simple` (`sha256=681c96a9fd115433ca9100f12746363d23c424e90ad3893e64e75de507dde4d7`)
  - **Sanity Receipt:** `stage2-sanity: pass` (`sha256=5af7e37ec973edb26f28befa2ccd7d7d9f6061a564a67f74001239465c86eeaa`)
- **Fresh Seed Binary (`SEED`, `stage=seed`):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-llvm-seed-bin/simple`
  - **Binary SHA256:** `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`
- **Execution Guards:** Sequential execution under `systemd-run --user --scope -p MemoryMax=5G`, `SIMPLE_LIB=$PWD/src`, `SIMPLE_FILE_WORKERS=1` for native builds, `MALLOC_PERTURB_=170` for native executables, zero phased HIR/MIR/OBJ builds.

## Summary Table (11 Bucket 1 Candidates: 1 CLOSED, 10 SKIPPED/HELD)

| # | Sev | Bug ID | Verdict | Summary of Live Verification / Skip Reason |
|---|---|---|---|---|
| 1 | P2 | `hir_rejects_return_unit_in_untyped_main_2026-09-01` | SKIPPED (HELD) | Fix (`ast_expr_is_unit_literal_v1`) present in `6092edd06d`. Live `S2 run examples/09_embedded/simpleos_nvme_fw/fw/admin_transport_check.spl` under `MemoryMax=5G` lowered all 165 modules (0 untyped-return errors) and passed 38/38 selftests up to `overlapping regions are not disjoint (0)`, then exited `RC=143` at 147s inside `admin_open()`. Blocker `blk_p3p4_compiler_with_fix` requires `ADMIN TRANSPORT OK` under `simple run`. |
| 2 | P2 | `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` | SKIPPED (HELD) | Fix `2ebc6176ce` is ancestor of `6092edd06d` and workaround is retired at `src/lib/common/sdn/parser.spl:33`, but blocker `blk_c21fb_textbytes` requires self-hosted native `test_runner_build` (`src/app/test_runner_new/main.spl`), which exceeds the single-worker `MemoryMax=5G` cap and time budget under current host contention. |
| 3 | P2 | `parser_nested_block_do_import_typed_var_gaps_2026_11_07` | SKIPPED (HELD) | Fix (`a5f60550ee`/`de200d5e0b`) is ancestor of `6092edd06d`. Live `S2 run test/01_unit/compiler/parser/import_alias_new_refused_spec.spl` under `MemoryMax=5G` reached 142/266 HIR modules before 300s timeout (`RC=124`), and prior 8G runs hit earlyoom `RC=143` during double interpretation. Blocker `blk_selfhost_do_bridge` remains unmet under `MemoryMax=5G`. |
| 4 | P2 | `shb_cache_process_file_never_parses_the_source_2026-12-25` | SKIPPED (HELD) | Fix (`parse_extract_write_shb` in `shb_cache.spl:95`) present in `6092edd06d`. Fresh seed replay PASSED `shb_cache_spec.spl` 7/7 and `watcher_shb_client_cache_spec.spl` 3/3. Live `S2 native-build --backend llvm` of `shb_cache_spec.spl` (305 modules) reached 266/305 cached modules then hit `RSS-CAP` (`subtree_rss_kib=5029754`, `cap_kib=5242880`, `exit=-3`) on `primary_expr` (and spec misses `ExpectScalarMatcher` in native-build); standalone 286-module `shb_both_probe.spl` timed out (`RC=124`) under `MemoryMax=5G`. Compiled Stage-2 SHB proof remains pending. |
| 5 | P2 | `shb_extractor_puts_type_numbers_into_text_fields_2026-12-25` | SKIPPED (HELD) | Fix (`parser_type_signature_text_v1` in `shb_extractor.spl:162`) present in `6092edd06d`. Fresh seed replay PASSED `shb_interface_types_spec.spl` 4/4 and `watcher_shb_client_cache_spec.spl` 3/3. Same standalone 286-module compiled Stage-2 native probe timed out (`RC=124`) under `MemoryMax=5G`. Compiled Stage-2 SHB proof remains pending. |
| 6 | P3 | `interp_statement_order_without_surfaces_silent_2026-12-23` | SKIPPED (HELD) | Fix `3a2c1ef091a` is ancestor of `6092edd06d`. Blocker `blk_r2b_stage2` requires `S2 run test/01_unit/compiler/backend/imported_module_statements_run_spec.spl` (544-module closure); since a smaller 279-module `S2 run` (`legacy_interp_index_error_spec.spl`) hit `RC=143` under `MemoryMax=5G`, this exceeds `MemoryMax=5G`. |
| 7 | P3 | `legacy_interpreter_index_error_texts_2026-12-23` | SKIPPED (HELD) | Fix `8e11cb8cf8b` is ancestor of `6092edd06d`. Live `S2 run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` under `MemoryMax=5G` completed HIR lowering of all 279 modules at 323s, then exited `RC=143` at 329s during execution. Blocker `blk_r2b_stage2` remains unmet under `MemoryMax=5G`. |
| 8 | P3 | `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12` | SKIPPED (HELD) | Fix `96a9f450df2` is ancestor of `6092edd06d`. Blocker `blk_c21fb_bridge` explicitly requires more than 6 GB RAM for the 1048-module `scv_semantic_validation_receipt_bridge_v1_spec.spl`, incompatible with the `MemoryMax=5G` cap. |
| 9 | P3 | `simple_lint_ast_rules_unwired_2026-07-19` | SKIPPED (HELD) | Fix (`ARG002` `LintLevel.Deny` in `entry_and_fixes.spl:478`) present in `6092edd06d`. Blocker `blk_p5a_w3_thor` requires a 684-module `lint_entry.spl` native build (>90 min on a quiet machine) or a full Stage-4 CLI (`S2` is `core-host-slim` without optional `lint`). |
| 10 | P3 | `closure_parity_check_exempts_authored_imports_2026-12-23` | **CLOSED** | Fix `3303c1c0230aa86f79f929f0e18c940cd5da6e36` is ancestor of `6092edd06d`. Exact 2020-file bit-for-bit coordinator vs worker parity SHA-256 match on `src/app/cli/main.spl` (`05e65e76a18fbaa8cc6ba698051d9fe926606c1e1de0f90066803d3893b18bcf`), negative control fails loudly with `CLOSURE_PARITY_MISMATCH`, positive control clears Phase 1 with 0 errors, `S2 native-build --backend llvm` with `SIMPLE_CLOSURE_PARITY_CHECK=1` passes, and both seed specs pass 2/2. |
| 11 | P3 | `llvm_struct_receiver_guard_never_on_main_2026-12-22` | SKIPPED (HELD) | Confirmed obsolete (`rt_struct_receiver_valid` absent from `src/compiler/70.backend/`, guard spec/gate/smoke absent). Closing requires modifying CI gate `scripts/check/check-bug-close-evidence.shs` (whose 49-fixture selftest count is pinned in `test/01_unit/check/bug_close_gates_policy_parity_prevention_spec.spl`); left for a dedicated gate-policy PR. |

## Detailed Verification Record for Closed Shard

### `closure_parity_check_exempts_authored_imports_2026-12-23` — CLOSED

- **Fix Ancestry in `S2` (`6092edd06d1c694e8d178b9288e4bdf03f578e97`):**
  - `git merge-base --is-ancestor 3303c1c0230aa86f79f929f0e18c940cd5da6e36 6092edd06d1c694e8d178b9288e4bdf03f578e97` -> `RC=0`.
- **Stage-2 Coordinator Closure Walk on `src/app/cli/main.spl` (`S2`, `stage=stage2`):**
  - Command: `SIMPLE_LIB=$PWD/src SIMPLE_FILE_WORKERS=1 SIMPLE_CLOSURE_PARITY_CHECK=1 $S2 native-build --backend llvm --verbose --entry-closure --entry src/app/cli/main.spl -o /tmp/wave6a5a/cli_parity_probe`
  - Observed: `[parse-closure] parent_walks=1 selected=2020`, `unit_inventory_manifest.sdn` lists 2020 unique `.spl` entries whose snapshot-prefixed sorted SHA-256 (`driver_closure_set_digest_v1`) is `05e65e76a18fbaa8cc6ba698051d9fe926606c1e1de0f90066803d3893b18bcf`.
- **Stage-2 Worker Closure Walk Negative Control (`S2 check`, `stage=stage2`):**
  - Command: `SIMPLE_LIB=$PWD/src SIMPLE_CLOSURE_PARITY_CHECK=1 SIMPLE_NATIVE_CLOSURE_COORDINATOR_DIGEST=0000 $S2 check src/app/cli/main.spl`
  - Observed (`50s`): `[first-compile-error] CLOSURE_PARITY_MISMATCH: coordinator=0000 worker=05e65e76a18fbaa8cc6ba698051d9fe926606c1e1de0f90066803d3893b18bcf worker_files=2020 added=2019`
  - Proves the worker closure re-walk parity check is active and computes the exact same 2020-file set and 64-hex SHA-256 (`05e65e76a18fbaa8cc6ba698051d9fe926606c1e1de0f90066803d3893b18bcf`) as the coordinator (0 authored files left falsely exempt).
- **Stage-2 Worker Closure Walk Positive Control (`S2 check`, `stage=stage2`):**
  - Command: `SIMPLE_LIB=$PWD/src SIMPLE_CLOSURE_PARITY_CHECK=1 SIMPLE_NATIVE_CLOSURE_COORDINATOR_DIGEST=05e65e76a18fbaa8cc6ba698051d9fe926606c1e1de0f90066803d3893b18bcf $S2 check src/app/cli/main.spl`
  - Observed:
    - `[build] phase=source_closure state=running unit_kind=files done=2020 total=2020 remaining=0 succeeded=2020 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=50661 dt_ms=3855 current=complete`
    - `[build] phase=load_sources state=running unit_kind=files done=2677 total=2677 remaining=0 succeeded=2677 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=75936 dt_ms=25275 current=complete`
    - `[build] phase=parse state=running unit_kind=files done=0 total=2020 remaining=2020 succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=79022 dt_ms=3086 current=pending`
    - Zero `CLOSURE_PARITY_MISMATCH` errors.
- **Stage-2 Native LLVM Build and Execution (`S2`, `stage=stage2`, `execution=native`, `backend=llvm`):**
  - Command: `SIMPLE_LIB=$PWD/src SIMPLE_FILE_WORKERS=1 SIMPLE_CLOSURE_PARITY_CHECK=1 $S2 native-build --backend llvm --entry-closure --entry build/wave6a5a/parity_small/main.spl -o /tmp/wave6a5a/parity_small_bin`
  - Observed: `BUILD_RC=0`, `MALLOC_PERTURB_=170 /tmp/wave6a5a/parity_small_bin` -> `PARITY_NATIVE_OK=42` (`RUN_RC=0`).
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`):**
  - `test/01_unit/compiler/driver/closure_parity_unexempt_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
  - `test/01_unit/compiler/driver/closure_parity_same_dir_unexempt_prevention_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
