# Plan 12 Completion Report — GitHub RC (`rc-1.0.0-rc.74`), Bootstrap P5 & P5 App/Tool Linux + QEMU Closure

- **Date:** 2026-12-16
- **Host / Arch:** `thor` (`linux-aarch64`) + QEMU (`qemu-system-aarch64`, `qemu-system-x86_64`)
- **Base Branch:** `release/1.0.0` (Plan 12 `P5A-W3` merge commit `84c308c8bd8`)
- **Inventory:** `doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn`
- **Empirical Receipts:** `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`

---

## 1. Wave Execution Ledger (`P5A-W0` – `P5A-W6`)

| Wave | PR | Merge Commit | Scope | Status |
|---|---|---|---|---|
| `P5A-W0` | `#17687` | `11712153594` | `GH-RC74` admission, Plan 12 + Carbon Linux/QEMU replan, 97-record SDN inventory, SPipe spec + manual | `COMPLETED` |
| `P5A-W1` | `#17801` | `11b44c46737` | Root fixes + dual SSpecs/manuals (`test_runner_new` descendant PGID reap, `package.registry` `Result<(), text>` diagnostics, `process-tree-rss-watchdog.pl` + `admit-built-stage2-compiler-tests.shs` consecutive slow-sample guard) | `COMPLETED` |
| `P5A-W2` | `#17905` | `d4b5ce498c1` | Empirical `GH-RC74` + `STAGE2-97F762A` + QEMU verification matrix, `thor_linux_qemu_receipts.sdn`, native `baremetal_image_scan_timing_probe`, 4 new SSpec/prevention specs + `.md` manuals | `COMPLETED` |
| `P5A-W3` | `#17907` | `84c308c8bd8` | Tracking DB closure (`7` bugs + `5` TODOs = `12` closed), Tracking v2 classification/receipts/disposition, `61` empirical `*_blockers` rows, `43` `.sdn` shards/files resealed with `.xxh3_*.csm` | `COMPLETED` |
| `P5A-W4` | `#17909` | `f676760a2fb` | Sync `plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn` with live DB state, `/verify` readiness + push gates, final completion report, worktree cleanup | `COMPLETED` |
| `P5A-W5` | `#17999` | `3a0db90f23b` | Parallel Cranelift empirical probe (`objdump` + `-134` trap), satellite repo transfers (`simple-caret-suite#24`, `simple-os#9`), `todo:1479` close, `open -> blocked` sync (**`0` `open` remaining**) | `COMPLETED` |
| `P5A-W6` | PR #7 | *(this wave)* | 4-lane parallel fixes (`regex_nfa/utils`, `sql_parser`, `js_engine`, extended `core-c-bootstrap` capsule -> native `simple_mcp_server` link), dual SSpecs + `.md` manuals, closed `regex_engine_no_spl_candidate_verify_api_2026-06-15` | `COMPLETED` |

---

## 2. Final 97-Record Tracking DB Accounting

All **97** Plan 12 records (`54` bugs + `43` TODOs) across `P5-S0`..`P5-S5` are accounted for on `release/1.0.0`:

| Category | Bugs | TODOs | Total | Notes |
|---|---:|---:|---:|---|
| Closed by Plan 12 (`P5A-W3` `#17907`) | 7 | 5 | 12 | `status=closed`, Tracking v2 `reviewed` + `acceptance_receipts` + `disposition=completed` + non-truncating `.md` evidence |
| Closed / `fixed` / `wontfix` upstream on `release/1.0.0` | 12 | 8 | 20 | Includes 3 closed concurrently between W2 and W3 (`ui_web_connstream_tcp_write_all_text_type_2026-12-15`, `registry_client_status_bools_to_result_2026-12-16`, `browser_engine_css_contain_size_unimplemented_2026-08-08`) |
| Classified & kept open/pending/blocked with `*_blockers` (`P5A-W3` `#17907`) | 35 | 26 | 61 | Every item has an explicit `bug_blockers` (`blk_p5a_w3_thor`) or `todo_blockers` (`blk_p5a_w3_<id>`) row tied to empirical receipts |
| Foreign-claimed TODOs untouched | 0 | 4 | 4 | TODOs `377`, `752`, `972`, `1106` preserved verbatim |
| **Total** | **54** | **43** | **97** | **32 closed/`fixed`/`wontfix` + 61 explicitly blocked + 4 foreign-claimed** |

### Subsystem Breakdown

| Subsystem | Plan 12 Closed (`#17907`) | Upstream Closed/`fixed`/`wontfix` | Blocked (with W3 Blocker Row) | Foreign-Claimed | Total |
|---|---:|---:|---:|---:|---:|
| `P5-S0` (GH RC + Bootstrap P5) | 4 | 0 | 12 | 3 | 19 |
| `P5-S1` (Phase 5 Essential Apps) | 1 | 7 | 7 | 1 | 16 |
| `P5-S2` (Phase 5 Essential Tools) | 4 | 2 | 18 | 0 | 24 |
| `P5-S3` (Standalone Apps & Compiler Tools) | 2 | 4 | 11 | 0 | 17 |
| `P5-S4` (Headless Web/UI CPU) | 0 | 3 | 6 | 0 | 9 |
| `P5-S5` (QEMU App/WM/Baremetal) | 1 | 4 | 7 | 0 | 12 |
| **Total** | **12** | **20** | **61** | **4** | **97** |

---

## 3. Items Closed by Plan 12 (`PR #17907`, `P5A-W3`)

### 7 Closed Bugs
1. `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16` (`P5-S0`): Fixed in `PR #17801`; verified via dual SSpecs `test/01_unit/scripts/rss_watchdog_session_helper_clang_lld_repro_spec.spl` + `test/01_unit/scripts/rss_watchdog_session_helper_clang_lld_prevention_spec.spl`.
2. `stage2_admitted_run_exit_code_ignores_main_return_2026-12-11` (`P5-S0`): Verified `STAGE2-97F762A` `run` and bare-file dispatch return `0` and `1` (`S2_RUN_0=0`, `S2_RUN_1=1`, `S2_BARE_0=0`, `S2_BARE_1=1`).
3. `simpleos_server_credential_zeroization_gap_2026-08-14` (`P5-S1`): Verified on `STAGE2-97F762A` via `credential_zeroization_spec.spl` (`7/7 PASS`) + `test/01_unit/lib/database/server/credential_bytes_zeroization_wipe_prevention_spec.spl` (`2/2 PASS`).
4. `test_runner_directory_mode_nested_runner_kill_orphans_spec_group_2026-12-16` (`P5-S2`): Descendant PGID reap landed in `PR #17801` (`src/app/test_runner_new/{client_death_watch.spl,main.spl,test_runner_execute.spl}`).
5. `lsp_mcp_text_stdout_tagged_value_abi_2026_10_12` (`P5-S2`): Native `851K` `simple_lsp_mcp_server` verified via `lsp_native_stdio_protocol_test.py` (`LSP_NATIVE_PROTO_RC=0`, JSONL `3.3ms` + `Content-Length` `2.9ms`, 25 tools, parent-kill self-exit `True`).
6. `lsp_mcp_nonposition_timeout_success_2026_11_03` (`P5-S2`): Verified via `lsp_timeout_result_spec.spl` (`7/7 PASS` native) + `test/01_unit/app/simple_lsp_mcp/lsp_nonposition_timeout_envelope_prevention_spec.spl` (`2/2 PASS` native via `GH-RC74`).
7. `baremetal_image_perf_probe_no_verdict_2026-08-12` (`P5-S5`): Landed in `PR #17905`; native `baremetal_image_scan_timing_probe` ran `6.0ms` (`p50_ns=3703` bounded vs `117762` full, `engine=native execution_fallback=false`), `verdict_spec` `1/1 PASS`, `receipt_regression_spec` `2/2 PASS`.

### 5 Closed TODOs
1. `1279` (`P5-S0`): `sh scripts/check/check-phase5-backend-dispatch.shs` PASS (`2994` compiler sources, `count=71`).
2. `1403` (`P5-S0`): `STAGE2-97F762A` `run` & bare-file exit `0`/`1` probes PASS.
3. `1496` (`P5-S2`): `test_runner_new` descendant PGID reap fix merged in `PR #17801`.
4. `1485` (`P5-S3`): `registry_client_status_bools_to_result_spec` (`3/3 PASS`) + `regression_spec` (`2/2 PASS`); companion bug `registry_client_status_bools_to_result_2026-12-16` marked `fixed`.
5. `1250` (`P5-S3`): Native `817K` `simple_tracking` benchmarked on disposable `1,355,081`-byte `todo_db.sdn` (`list=11.65s`, `stats=11.37s`, `show=11.61s`, `close 1248 open->closed=1.09s`, `rss=397580 KiB`, lines `5078 == 5078`).

---

## 4. Verified Producer & Binary SHA-256 Digests

| ID | Path | SHA-256 |
|---|---|---|
| `GH-RC74-P3B` | `build/rc-qualified/rc74/extracted/simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple-runtime` | `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857` |
| `STAGE2-97F762A` | `/home/yoon/dev/simple/build/bootstrap/pinned-src/pinned-97f762a2c3e7/build/phase_snapshots/phase1_1797335734_phase2_1797336773/simple` | `d20e3fa3dd4832f5cb23060466e84f2b3b530f4c67275326c9f27ed1f2bb2c27` |
| `core_c_bootstrap` | `build/core-c-runtime/core-c-bootstrap/libsimple_runtime.a` | `2de6e3327a59eb93c6ea2b872d4f142388ba4e0f7a547663bdc226697d0b683d` |
| `simple_tracking_native` | `build/p5-tools/simple_tracking` | `86a4ea84dbf1fc176eacf6ce2e4e7be1586ee7b3315d10c2ca1b7b8de0a06083` |
| `simple_lsp_mcp_native` | `build/p5-tools/simple_lsp_mcp_server` | `ce8a264daa26160785d22567955bc529e842b2c5b65e2aeccde6fbd56abbe06c` |
| `baremetal_probe_bin` | `baremetal_image_scan_timing_probe` (native executable) | `04dfcfb65ca49323628a7f33342de95367eb0ae3bd4c8a96ef04791cd6cd0ff5` |

---

## 5. Remaining Blocked Residuals (61 Items) — Follow-Up Prerequisites

All 61 non-foreign open/pending/blocked items carry explicit empirical `bug_blockers` / `todo_blockers` rows added in `PR #17907`. Major root prerequisites:

1. **Two-Phase Repository Split Freeze (`config/check/frozen_migrated_sources.sdn`):** `src/app/llm_caret`, `src/app/devhub`, and `src/app/editor` are `phase1_frozen`; parity/trace/JIT/timeout fixes belong in the extracted sibling repositories (`todo:1280`, `todo:1283`, `llm_caret_http_attempt_timeout`, `devhub_secured_db_key_session_open_failure_2026_10_27`, `editor_jit_run_route_blockers_2026-05-28`).
2. **Admitted `aarch64` Stage 3 / Stage 4 Full CLI & Runtime C Export Closure:** Required for `simple_mcp_server` native linking (`rt_string_from_byte_array` & `rt_process_exists` absent from `GH-RC74` runtime bundle), `bootstrap-from-scratch.sh` protected wiring (`todo:1281`), and compiler/Stage-3/4 regressions (`todo:1269`, `todo:1375`, `todo:1378`, `todo:1397`, `todo:1445`, `todo:1479`, `rc74_spk_runtime...`, `stage2_empty_list...`, `simpleos_stage3...`, `pure_llvm_archive...`, `app_launchers...`, `stage2_compiler_mcp_entry...`, `stage2_mcp_mir_sdnvalue...`, `todo:1447`).
3. **Pure-Simple Interpreter & `GH-RC74` Compiler Defects:** `sql_parser.spl:264:14` & `regex_nfa.spl:169:34` `cannot cast text to an integer` (`linux_secure_server...`, `regex_engine...`), `sdn_tuple_receiver_spec` `0/3`, `dist_build_issued_root_authority_spec` `2/3`, `js_engine_no_dom_bom_globals_2026-07-11` `LogLevel`/parser errors, `GH-RC74` ICE on `scv_receipt_bridge...`, and `>600s`–`1500s` compilation budgets on large LSP/`browser_engine` closures.
4. **Live `test_daemon` & Architecture Contracts:** `test_daemon_freezes_env_binary_override_dead_2026-08-02` (`TD_ENV_RC=1`, `TD_AMORT_RC=1`), `simple_pipe_codebase_duplicate_scan_2026-08-24` / `todo:1393` (watcher freshness contract).
5. **Host / QEMU / Cross-OS Device Capabilities Absent on `thor`:** `/dev/kvm` permission + `ramfb_device: false` (QEMU 8.2.2 `aarch64`), `hda-pci-enable-provider-missing` (QEMU `x86_64` WM), `libssl-dev`, `podman`, Vulkan ICD, interactive SDL display, and Windows/FreeBSD/macOS guests (`todo:1188`, `todo:1163`, `wm_guest_css_var...`, `simpleos_wm_4k...`, `todo:474`, `todo:485`, `todo:491`, `todo:870`, `todo:1324`, `todo:1480`, `2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows`).

Frozen legacy `doc/08_tracking/bug/bug_db.sdn` and foreign-claimed TODOs (`377`, `752`, `972`, `1106`) remain untouched.

---

## 6. Wave `P5A-W5` Parallel Closeout & Zero-`open` Final State (`2026-12-17`)

Following `plan12_p5_app_w5_carbon_hr_closeout_plan_2026-12-17.md`, all **28 remaining `open` records** (`6` bugs + `22` non-foreign TODOs) plus `2` split-repo `verification_pending` bugs were resolved across three parallel lanes:

1. **Direct Verified Closure (`1` TODO):** Closed `todo:1479` (`completed`) backed by upstream closure `0ba26bfbc130` (`mcp_win32_wrapper_{reproducer,prevention}_spec.spl`, `tools-76.1`).
2. **Two-Phase Satellite Split Transfers (`6` Items -> `wontfix` / `closed`, `disposition=superseded`):**
   - `ormastes/simple-caret-suite#24` (`85041d58e97193a2795508d34d232c1be4b9a2b2`): `app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19`, `todo:1280`, `todo:1283`.
   - `ormastes/simple-os#9` (`61e141d65f77708f6a4258107c4f84dc06a60d31`): `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`, `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14`, `todo:1163`.
3. **Empirical Cranelift Probe & `open -> blocked` Hygiene (`22` Items):**
   - `objdump -d` + minimal `main.spl` / `lib.common.io.types` `--backend=cranelift` probes on `GH-RC74` `bin/simple-runtime` (`ffd2e436...`) confirmed `0x25c9eac T spl_cranelift_new_aot_module_config_v2` calls `rt_trap_unimplemented` (`exit -134` / `SIGABRT(6)`), while `libsimple_compiler_backfill.a` holds the Rust implementation; updated `rc74_spk_runtime...`, `todo:1378`, and `20` other verified-blocked items (`4` bugs + `16` TODOs) to `blocked`. (`pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13` was already transitioned `open -> verification_pending` upstream in `44c2468f88f`.)
- **Final 97-Record Totals (W5):** **`40` terminal** (`29` `closed`, `10` `wontfix`, `1` `fixed`), **`53` non-foreign blocked/pending** (`27` `blocked`, `25` `verification_pending`, `1` `fix-implemented-verification-pending`), **`4` foreign-claimed `blocked`** (`377, 752, 972, 1106`), **`0` `open`**.

---

## 7. Wave `P5A-W6` 4-Lane Parallel Code Fixes, Capsule Link & Verification (`2026-12-17`)

1. **Regex Engine Fix & Bug Closure (`regex_engine_no_spl_candidate_verify_api_2026-06-15`):**
   - Removed `text as i64` runtime casts in `src/lib/nogc_sync_mut/tooling/regex_nfa.spl` and `regex_utils.spl`, modernized `test/01_unit/app/tooling/regex_utils_spec.spl` (`7/7 PASS` on `STAGE2-97F762A`), and added distinct prevention spec `test/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.spl` (`4/4 PASS`) + manual `doc/06_spec/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.md`. Closed bug (`status=closed`, `bug_disposition=fixed`, `close_evidence`).
2. **Extended `core-c-bootstrap` Capsule & Native `simple_mcp_server` Link:**
   - Added `runtime_core_io_exports.c` to `scripts/check/build-core-c-bootstrap-runtime-capsule.shs` (`79/79` checks PASS, `libsimple_runtime.a` sha256 `e3a92f0d75886a6247e09dee539589f0c73e48820b0c13054e5e9f913777787b`, `core_c_bootstrap_runtime_capsule_contract_spec.spl` `6/6 PASS`).
   - Built native `simple_mcp_server` via `GH-RC74` + extended capsule (`393` objects, `2,483,200` bytes, sha256 `120408639fdd9e8165eaf75af5ff4d417a3042944761110e1f4312b620c982ec`, `--probe` `189` tools `RC=0`, JSON-RPC stdio `RC=0`). Diagnosed remaining `mcp_stdio_integration_spec.spl` (`12/16`) failure in `main_editor_tools.spl:28` (`SIMPLE_MCP_REQUEST_SCOPE=1` `SIGSEGV`, `=0` passes `RC=0`).
3. **PureDatabase SQL Parser, JS Engine & Root-Cause Diagnostics:**
   - Fixed `sql_parser.spl` `_is_digit`/`_is_alpha` `text as i64` casts (`pure_sql_select_cache_spec.spl` Ex1 PASS); fixed `LogLevel` import, `nil -> None`, and `JsInterpreter` `bc_reg_*` `me` methods (`function_scope_chain_and_global_constructors_spec` `4/4`, `js_native_confinement_spec` `6/6`, `es2015_parser_prevention_spec` `4/4`, new `js_bytecode_reg_and_option_none_prevention_spec` `2/2` PASS on `STAGE2-97F762A`).
   - Audited `todo:1401` (`18/18` Node atomic journal PASS + `10/10` store PASS; pending Stage 3 review of `5213d49c8c30`), `todo:782/784/785/786`, `dist_build_issued_root_authority` (`seg.chars()` on `STAGE2`), `sdn_tuple_receiver_spec` (`Ok(1) == Ok(1)` fixed in `06c65e43d44`), and `test_daemon` unit specs (`8/8`, `6/6`, `3/3` PASS).
- **Updated 97-Record Totals (`P5A-W6`):** **`41` terminal** (`30` `closed`, `10` `wontfix`, `1` `fixed`), **`52` non-foreign blocked/pending** (`27` `blocked`, `24` `verification_pending`, `1` `fix-implemented-verification-pending`), **`4` foreign-claimed `blocked`** (`377, 752, 972, 1106`), **`0` `open`**.

---

## 8. Wave `P5A-W7` Native MCP/LSP Qualification, Pure-Simple Fixes & 9 Closures (`2026-12-17`)

1. **Native `simple_mcp_server` & `simple_lsp_mcp_server` Request-Scope Fixes & Integration Gates:**
   - Promoted `_tooling_roots` across request scopes in `src/lib/nogc_sync_mut/storage_roots/tooling_paths.spl` and `src/app/mcp/main.spl`, and added `transient_promote(found)` / `cli_current_exe_path_promote()` in `src/app/io/cli_ops.spl` and `src/app/simple_lsp_mcp/main.spl`.
   - Rebuilt native `simple_mcp_server` (`2,478,992` B, sha256 `6a43a5413ba89128536013b9911ce9f8fe9846191b9f9b8b9e57055514d215a8`, `--probe` `version=4.0.0 tools=189 tool_set=auto`, `393` objects) and `simple_lsp_mcp_server` (`1,107,016` B, sha256 `f2f86b85101600cc13b61fe976f298932b360283a57419209e4411fce812c367`, `214` objects) via `GH-RC74-P3B` + extended `core-c-bootstrap` capsule (`79/79` selfchecks, `libsimple_runtime.a` sha256 `2704efda32a049216cd0058e4938a9222a80d0c749773b3f90027e0943b07f79`).
   - Verified `test/02_integration/app/mcp_stdio_integration_spec.spl` (`16/16 PASS`, `spipe-docgen` `0 stubs`), `scripts/check/check-mcp-stdio-roundtrip.shs` (`3/3 PASS` in `1s`, `--selftest` `4/4 PASS`), `node test/02_integration/app/simple_lsp_mcp/lsp_process_lifecycle_test.cjs` (`11/11 PASS`), `mcp_tooling_roots_request_scope_promotion_spec.spl` (`2/2 PASS`), `mcp_request_scope_spec.spl` (`4/4 PASS`), `lsp_cli_exe_cache_request_scope_promotion_spec.spl` (`2/2 PASS`), `lsp_shutdown_exit_lifecycle_spec.spl` (`5/5 PASS`), and `lsp_diagnostics_timeout_spec.spl` (`2/2 PASS`).
2. **Engine2D, Distributed Build, Browser z-index, MIR & MCPGDB Closures:**
   - Fixed `ensure_kernel_table()` direct `self.kernel_table` writeback in `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` and `_host_segments_valid_v1` `seg.substring(j, j + 1)` in `src/app/build/host_path_policy.spl`.
   - Fixed `renderer_default_style()` in `signed_z_index_declaration_parse_prevention_spec.spl` (`2/2 PASS`) and added dual prevention SSpecs + SPipe manuals (`sdn_optional_receiver_tuple_destructure_prevention_spec.spl` `2/2`, `gdb_mi_strict_line_prefix_prevention_spec.spl` `2/2`). Verified `sdn_tuple_receiver_spec.spl` (`3/3 PASS` on `STAGE2-8056804`), `dist_build_issued_root_authority{,_native}_spec.spl` (`3/3`, `2/2`), `kernel_table_mut_writeback_spec.spl` (`2/2`), `seed_interpreter_mut_param_self_field_struct_writeback_spec.spl` (`6/6`), `negative_z_index_paint_order_chrome159_spec.spl` (`8/8`), and `gdb_mi_receipts_v1_spec.spl` (`5/5`).
3. **8 Bugs + `todo:1447` Closed & Honest Non-Closures:**
   - Closed `dist_build_issued_root_authority_2026-09-27`, `web_render_negative_z_index_parsed_positive_2026-11-28`, `kernel_table_mut_writeback_lost_through_nested_free_fn_2026-08-07`, `mcpgdb_mi_result_substring_admission_2026-12-01`, `stage2_mcp_mir_sdnvalue_optional_receiver_type_loss_2026-12-14`, `mcp_stdio_interpreter_gate_exceeds_cpu_guard_2026-08-10`, `stage2_compiler_mcp_entry_native_build_blocked_2026_11_11`, `lsp_mcp_server_process_leak_2026-07-05`, and `todo:1447` (`completed`) with `close_evidence`, `bug_acceptance`, `bug_acceptance_receipts`, and `bug_disposition=fixed`.
   - Kept `test_daemon_freezes_env_binary_override_dead_2026-08-02` (`TD_ENV_RC=1`, `TD_AMORT_RC=1` 2/4 invariants violated), `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12` (`1/2 passed, 1 failed` `CorruptPayload`), and `js_engine_no_dom_bom_globals_2026-07-11` (`page_scripts_bom_globals_spec` `RC=124` 60s timeout) at `verification_pending`.
- **Updated 97-Record Totals (`P5A-W7`):** **`50` terminal** (`39` `closed`, `10` `wontfix`, `1` `fixed`), **`43` non-foreign blocked/pending** (`26` `blocked`, `16` `verification_pending`, `1` `fix-implemented-verification-pending`), **`4` foreign-claimed `blocked`** (`377, 752, 972, 1106`), **`0` `open`**.
