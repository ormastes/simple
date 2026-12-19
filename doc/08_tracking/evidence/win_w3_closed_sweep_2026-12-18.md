# Windows W3-1 Closed-Bug Sweep Evidence (2026-12-18)

- **Lane:** W3-1 (`Win W3-1 Closed-Bug Sweep`)
- **Host / Environment:** `windows_x86_64`
- **Tested Commit:** `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` (`origin/release/1.0.0`)
- **Worktree:** `C:\dev\wt-w3-closed-sweep` (branch `work/rel100-w3-closed-sweep-20261218`)
- **Interpreter Binary:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`)
- **Environment:** `SIMPLE_LIB=C:\dev\wt-w3-closed-sweep\src`, `SIMPLE_BINARY=C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`

## Summary Table

| TODO | Bug Shard | Bug Status | Windows Re-Verify (`--mode=interpreter`) | Closable |
|---|---|---|---|---|
| `1348` | `module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13.sdn` | `closed` (`w4_win_633d8910_*`) | 4/4 PASS (2/2 + 2/2) | `YES` |
| `1349` | `module_resolver_test_single_file_mode_assert_fails_win_2026-12-13.sdn` | `closed` (`w4_win_633d8910_*`) | 3/3 PASS (1/1 + 2/2) | `YES` |
| `1517` | `scv_snapshot_index_drift_stdlib_edit_2026-12-16.sdn` | `closed` | 7/7 PASS (2/2 + 3/3 + 2/2) | `YES` |
| `1253` | `c_parser_library_specced_but_never_implemented_2026-08-04.sdn` | `closed` (ARM64) | 99/99 PASS across 7 specs | `NO` |
| `1362` | `network_coverage_illusion_and_spec_tree_duplication_2026-08-05.sdn` | `closed` | 35/35 PASS across 5 `test_ref` specs | `YES` |
| `1420` | `struct_param_mutation_semantics_2026-07-03.sdn` | `closed` (interp) | 18/18 PASS across 3 interp specs | `NO` |
| `1275` | `native_index_store_miscompile_rc71_2026-12-13.sdn` | `closed` (ARM64) | 7/7 SSpec + 11/11 smoke interp PASS | `NO` |

## Static Spec Audit (Stubs / Vacuous Assertions)

Checked all 18 SSpec files executed in this sweep for `pass_todo` and `expect(true).to_equal(true)`:
- `git -c gc.auto=0 grep -n "pass_todo\|expect(true).to_equal(true)" -- <18 specs>` -> exit `1` (0 matches).

---

## Group 1: Newly Closed Windows Bugs (`1348`, `1349`, `1517`)

### 1. TODO `1348` — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13.sdn` (`status: closed`, `disposition: fixed`, `decided_by: carbon-w4`, `2026-12-18`).
- **Recorded Windows Receipts in Bug Shard:**
  - `w4_win_633d8910_module_loader_rust` (`cargo test ... project_import_from_importer_outside_any_project_resolves_via_cwd_project_root` 1/1 + `project_fixture_masks_only_outer_markers_until_drop` 1/1, `source_sha: 633d8910f376`)
  - `w4_win_633d8910_module_loader_repro_spec` (2/2)
  - `w4_win_633d8910_module_loader_prev_spec` (2/2)
- **Source Stability:** `git diff 633d8910f376..b8fc4f00fcc -- src/compiler_rust/compiler/src/pipeline/module_loader.rs src/compiler_rust/compiler/src/fs_probe.rs` is empty.
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/01_unit/compiler/loader/win_module_loader_cwd_project_root_repro_spec.spl --mode=interpreter` -> `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `8.31s`)
  - `simple.exe test test/01_unit/compiler/loader/win_module_loader_cwd_project_root_prevention_spec.spl --mode=interpreter` -> `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `3.52s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `w4_module_loader_win_sspec_repro` | `receipt_id`: `w3_win_b8fc4f00_1348_repro` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `w4_module_loader_win_sspec_prevention` | `receipt_id`: `w3_win_b8fc4f00_1348_prev` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`

### 2. TODO `1349` — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/module_resolver_test_single_file_mode_assert_fails_win_2026-12-13.sdn` (`status: closed`, `disposition: fixed`, `decided_by: carbon-w4`, `2026-12-18`).
- **Recorded Windows Receipts in Bug Shard:**
  - `w4_win_633d8910_module_resolver_rust` (`cargo test ... module_resolver::tests::test_single_file_mode` 2/2 + `project_fixture_masks_only_outer_markers_until_drop` 1/1, `source_sha: 633d8910f376`)
  - `w4_win_633d8910_module_resolver_repro_spec` (1/1)
  - `w4_win_633d8910_module_resolver_prev_spec` (2/2)
- **Source Stability:** `git diff 633d8910f376..b8fc4f00fcc -- src/compiler_rust/compiler/src/module_resolver/mod.rs src/compiler_rust/compiler/src/fs_probe.rs` is empty.
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/01_unit/compiler/module_resolver/win_single_file_mode_isolation_repro_spec.spl --mode=interpreter` -> `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `3.45s`)
  - `simple.exe test test/01_unit/compiler/module_resolver/win_single_file_mode_isolation_prevention_spec.spl --mode=interpreter` -> `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `3.76s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `w4_module_resolver_win_sspec_repro` | `receipt_id`: `w3_win_b8fc4f00_1349_repro` | `result`: `pass` | `executed_count`: `1` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `w4_module_resolver_win_sspec_prevention` | `receipt_id`: `w3_win_b8fc4f00_1349_prev` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`

### 3. TODO `1517` — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/scv_snapshot_index_drift_stdlib_edit_2026-12-16.sdn` (`status: closed`, `disposition: fixed`, `2026-12-18`).
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/01_unit/app/compiler_entrypoint/scv_snapshot_index_drift_repro_spec.spl --mode=interpreter` -> `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `24.86s`)
  - `simple.exe test test/01_unit/app/compiler_entrypoint/scv_snapshot_index_drift_prevention_spec.spl --mode=interpreter` -> `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `28.92s`)
  - `simple.exe test test/01_unit/app/compiler_entrypoint/source_authority_stdlib_edit_spec.spl --mode=interpreter` -> `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`EXIT=0`, `16.17s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `drift_repro_spec` | `receipt_id`: `w3_win_b8fc4f00_1517_repro` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `drift_prevention_spec` | `receipt_id`: `w3_win_b8fc4f00_1517_prev` | `result`: `pass` | `executed_count`: `3` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `stdlib_edit_spec` | `receipt_id`: `w3_win_b8fc4f00_1517_stdlib` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`

---

## Group 2: Audit & Re-Verify Closed Common Bugs (`1253`, `1362`, `1420`) and `1275`

### 4. TODO `1253` — `closable: NO`

- **Linked Bug:** `doc/08_tracking/bug/db/c_parser_library_specced_but_never_implemented_2026-08-04.sdn` (`status: closed` 2026-12-17 on `linux_aarch64` at `3de75f02069`).
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/03_system/compiler/c_parser_spec.spl --mode=interpreter` -> `35 total, 35 passed, 0 failed` (`EXIT=0`, `3.96s`)
  - `simple.exe test test/02_integration/compiler/c_header_import_spec.spl --mode=interpreter` -> `6 total, 6 passed, 0 failed` (`EXIT=0`, `3.82s`)
  - `simple.exe test test/03_system/compiler/import_c_defines_spec.spl --mode=interpreter` -> `19 total, 19 passed, 0 failed` (`EXIT=0`, `3.56s`)
  - `simple.exe test test/03_system/compiler/import_c_match_spec.spl --mode=interpreter` -> `14 total, 14 passed, 0 failed` (`EXIT=0`, `3.45s`)
  - `simple.exe test test/03_system/compiler/import_c_spec.spl --mode=interpreter` -> `23 total, 23 passed, 0 failed` (`EXIT=0`, `3.06s`)
  - `simple.exe test test/02_integration/compiler/c_header_alias_spec.spl --mode=interpreter` -> `1 total, 1 passed, 0 failed` (`EXIT=0`, `3.21s`)
  - `simple.exe test test/02_integration/compiler/c_header_selected_spec.spl --mode=interpreter` -> `1 total, 1 passed, 0 failed` (`EXIT=0`, `2.99s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `crit_repro` | `receipt_id`: `w3_win_b8fc4f00_1253_repro` | `result`: `pass` | `executed_count`: `35` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `crit_prev` | `receipt_id`: `w3_win_b8fc4f00_1253_prev` | `result`: `pass` | `executed_count`: `6` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `todo_1253_c_parser_win_interp` | `receipt_id`: `w3_win_b8fc4f00_1253_c_parser_suite` | `result`: `pass` | `executed_count`: `99` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
- **Reason for `closable: NO`:**
  1. `todo_db.sdn` row `1253` explicitly requires repeating the compiler harness controls on **deployed tools** and verifying the shared C header parser and `import_c` frontend on a **source-matched self-hosted runtime**. Deployed Windows binaries in `bin/release/x86_64-pc-windows-msvc/` and `bin/release/bootstrap-rc-1.0.0-rc.76/` are dated `2026-12-15` (pre-dating the 2026-12-17 C-parser fixes), and no Windows deployed-tool or source-matched self-hosted runtime receipt exists.
  2. `1253` also requires running compiler and library checks (`check src/compiler`, `check src/lib`) with **MCP and LSP smoke tests**, for which no receipts exist in the bug shard or `todo_db.sdn`.
  3. `1253` requires separate TestDB (`doc/08_tracking/test/test_db.sdn`) reproducer and prevention receipts before closing, and `doc/08_tracking/test/test_db.sdn` does not contain `test/02_integration/compiler/c_header_import_spec.spl`.

### 5. TODO `1362` — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/network_coverage_illusion_and_spec_tree_duplication_2026-08-05.sdn` (`status: closed`, `applicability: common`, `confidence: reviewed`, `policy: one_eligible`, `2026-12-17`).
- **Duplicate Spec Tree Check:** `Test-Path test/unit` -> `False`; `Test-Path test/integration` -> `False`.
- **Fresh Windows Interpreter Runs (all 5 `test_ref` specs from `bug_acceptance`):**
  - `simple.exe test test/02_integration/app/ui.web/ws_e2e_spec.spl --mode=interpreter` -> `17 total, 17 passed, 0 failed` (`EXIT=0`, `9.59s`) — real loopback `127.0.0.1:0` socket upgrade/frame/refusal tests
  - `simple.exe test test/02_integration/app/ui.web/connstream_tcp_read_spec.spl --mode=interpreter` -> `7 total, 7 passed, 0 failed` (`EXIT=0`, `8.55s`) — real loopback `ConnStream.from_tcp` read/write tests
  - `simple.exe test test/01_unit/lib/http/response_empty_guard_spec.spl --mode=interpreter` -> `4 total, 4 passed, 0 failed` (`EXIT=0`, `7.42s`) — includes isolated child runs of `gc_async_mut/http/response_spec.spl` and `nogc_async_mut/http/response_spec.spl`
  - `simple.exe test test/01_unit/lib/http/response_plain_text_helper_dedup_spec.spl --mode=interpreter` -> `4 total, 4 passed, 0 failed` (`EXIT=0`, `2.92s`)
  - `simple.exe test test/01_unit/lib/http/request_empty_guard_spec.spl --mode=interpreter` -> `3 total, 3 passed, 0 failed` (`EXIT=0`, `6.07s`) — includes isolated child run of `nogc_async_mut/http/request_spec.spl`
- **Tracking v2 §9 Receipt:**
  - `criterion_id`: `ws_and_http_behavioral_specs` | `receipt_id`: `w3_win_b8fc4f00_1362_ws_http` | `result`: `pass` | `executed_count`: `35` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`

### 6. TODO `1420` — `closable: NO`

- **Linked Bug:** `doc/08_tracking/bug/db/struct_param_mutation_semantics_2026-07-03.sdn` (`status: closed`, `disposition: fixed`, `2026-12-16` with `interpreter`-only receipts).
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/01_unit/compiler/semantics/struct_class_param_value_ref_repro_spec.spl --mode=interpreter` -> `2 total, 2 passed, 0 failed` (`EXIT=0`, `6.64s`)
  - `simple.exe test test/01_unit/compiler/semantics/struct_param_mutation_decision_prevention_spec.spl --mode=interpreter` -> `2 total, 2 passed, 0 failed` (`EXIT=0`, `5.51s`)
  - `simple.exe test test/03_system/interpreter/interp_value_semantics_b35_spec.spl --mode=interpreter` -> `14 total, 14 passed, 0 failed` (`EXIT=0`, `9.91s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `repro_spec` | `receipt_id`: `w3_win_b8fc4f00_1420_repro` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `prevention_spec` | `receipt_id`: `w3_win_b8fc4f00_1420_prev` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `todo_1420_b35_interp` | `receipt_id`: `w3_win_b8fc4f00_1420_b35` | `result`: `pass` | `executed_count`: `14` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
- **Reason for `closable: NO`:**
  - `todo_db.sdn` row `1420` explicitly requires verifying struct and class parameter mutations against the documented semantics **across interpreter and native execution** (`todo_classification` records `interpreter vs native mutation parity verification open`). Neither `struct_param_mutation_semantics_2026-07-03.sdn` nor `todo_db.sdn` has native (Cranelift/LLVM) execution parity receipts; `site_j_mut_sibling_drops_struct_entry_copy_2026-12-15.sdn` remains `verification_pending`; `browser_engine_free_fn_arg_mutation_lost_2026-06-30.md` remains `PARTIALLY-RESOLVED`; and W1006 plain-param enforcement migration (`TODO 1217`) is still staged.

### 7. TODO `1275` — `closable: NO`

- **Linked Bug:** `doc/08_tracking/bug/db/native_index_store_miscompile_rc71_2026-12-13.sdn` (`status: closed`, `2026-12-17` on `linux_aarch64`).
- **Scope Selectors (`todo_db.sdn`):** `host_os=windows`, `abi=msvc`, `stage=stage2`.
- **Fresh Windows Interpreter Runs:**
  - `simple.exe test test/01_unit/compiler/50.mir/native_enum_join_not_int_boxed_spec.spl --mode=interpreter` -> `5 total, 5 passed, 0 failed` (`EXIT=0`, `29.96s`)
  - `simple.exe test test/01_unit/compiler/50.mir/native_index_store_enum_join_prevention_spec.spl --mode=interpreter` -> `2 total, 2 passed, 0 failed` (`EXIT=0`, `4.10s`)
  - `simple.exe run test/04_smoke/native_index_store_conditional_push.spl --mode=interpreter` -> `native index store conditional push: 4 checks, 0 failures` (`EXIT=0`, `0.04s`)
  - `simple.exe run test/04_smoke/native_index_store_try_join.spl --mode=interpreter` -> `native index store try join: 3 checks, 0 failures` (`EXIT=0`, `0.04s`)
  - `simple.exe run test/04_smoke/native_index_store_result_push.spl --mode=interpreter` -> `native index store result push: 4 checks, 0 failures` (`EXIT=0`, `1.23s`)
- **Tracking v2 §9 Receipts:**
  - `criterion_id`: `crit_repro` | `receipt_id`: `w3_win_b8fc4f00_1275_repro` | `result`: `pass` | `executed_count`: `5` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `crit_prev` | `receipt_id`: `w3_win_b8fc4f00_1275_prev` | `result`: `pass` | `executed_count`: `2` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
  - `criterion_id`: `crit_interp_smoke_baseline` | `receipt_id`: `w3_win_b8fc4f00_1275_smoke_interp` | `result`: `pass` | `executed_count`: `11` | `environment_id`: `windows_x86_64` | `execution_mode`: `interpreter` | `backend`: `interpreter` | `stage`: `seed` | `source_sha`: `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` | `artifact_digest`: `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref`: `doc/08_tracking/evidence/win_w3_closed_sweep_2026-12-18.md`
- **Reason for `closable: NO`:**
  - `1275` is scoped to `host_os=windows; abi=msvc; stage=stage2` and requires Windows Stage-2 MSVC native replay of `native_index_store_conditional_push.spl` and full `Value` `native_index_store_result_push.spl` (whereas the linked bug only recorded `linux_aarch64` Stage-2 Cranelift receipts for `conditional_push` and `try_join`, and `result_push` timed out at 180s on ARM64). No Windows Stage-2 MSVC native receipt exists.
