# Windows TODO T3 Seed Verification Evidence (2026-12-18)

- **Lane:** `Win TODO T3 Seed Verify`
- **Host / Environment:** `windows_x86_64`
- **Tested Commit:** `d0816f32fa730b03851892c56c85e3d73c30720b` (`origin/release/1.0.0`)
- **Worktree:** `C:\dev\wt-wintodo-t3-seed-verify` (branch `work/rel100-wintodo-t3-seed-verify-20261218`)

## Toolchain & Prebuilt Binary Audit

1. `C:\dev\simple\bin\simple.exe` (`2026-12-05`, `build-commit: 1343b77bbaa783bb426683cbf50eb8654bed251d`, `sha256:a2e9dd36d0e0f6c2e452fe645c52da140c3f0ee0725ab19227cf80a027bca39a`):
   - Failed to run `test` on `release/1.0.0` specs due to older parser support (`error: semantic: src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator @representation_boundary on function cli_arg_count`, exit `1`).
2. `C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe` (`2026-12-15`, `simple-bootstrap 1.0.0-rc.1`):
   - `simple.exe test ...` returned `error: unknown command 'test'` (exit `1`).
3. `C:\dev\simple\src\compiler_rust\target\bootstrap\deps\simple.exe` (byte-identical to `target\bootstrap\simple.exe`, `2026-12-10`, `build-commit: 3643a5c531ad38988479da82b235f8fcdf310e7d`, `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`):
   - Executed all four assigned SSpecs cleanly in `--mode=interpreter` (exit `0`).
4. Prebuilt Rust `simple_compiler-*.exe` unit test binary:
   - Absent in `C:\dev\simple\src\compiler_rust\target\debug\deps\` (contains `2026-12-10` dependency `.rlib`s up to `libsimple_type`, no `simple_compiler` binary) and `C:\dev\simple\src\compiler_rust\target\release\deps\` (absent).
   - Full Rust workspace rebuild was prohibited (`Do NOT trigger a full Rust workspace rebuild`).

## Assigned TODO Verdicts

### 1. TODO 1341 (`jit_sandbox_native`) — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13.sdn` (`status: closed`, `disposition: fixed`, `decided_at: 2026-12-18`, `decided_by: lane-b-p5`).
- **Source Stability:** `git diff 9b08dd1099ab..HEAD -- src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native_tests.rs` is empty.
- **Recorded Rust Unit Test Receipt:**
  - `criterion_id`: `w3_jit_sandbox_msvc_cargo_lib`
  - `receipt_id`: `laneb_win_9b08dd10_jit_msvc_cargo_lib`
  - `result`: `pass` (`executed_count: 47`; 47 passed, 0 failed, 2 ignored, 43.15s)
  - `environment_id`: `windows_x86_64`, `execution_mode`: `rust_cargo_test`, `backend`: `rust_seed`, `stage`: `phase1`, `source_sha`: `9b08dd1099ab`, `artifact_digest`: `none`
- **Fresh SSpec Runs (`d0816f32fa730b03851892c56c85e3d73c30720b`, `--mode=interpreter`, `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`):**
  - `test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_prevention_spec.spl`: `1 total, 1 passed, 0 failed` (`outcome=OK`, `EXIT=0`)
  - `test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_reproducer_spec.spl`: `1 total, 1 passed, 0 failed` (`outcome=OK`, `EXIT=0`)

### 2. TODO 1348 (`module_loader` TEMP under unrelated source tree) — `closable: NO`

- **Linked Bug:** `doc/08_tracking/bug/db/module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13.sdn` (`status: verification_pending`).
- **Source Stability:** `git diff e86b70fe8d1c..HEAD -- src/compiler_rust/compiler/src/pipeline/module_loader.rs src/compiler_rust/compiler/src/fs_probe.rs` is empty.
- **Recorded Rust Unit Test Receipt:**
  - `criterion_id`: `w4_module_loader_win_cargo_lib`
  - `receipt_id`: `laneb_win_e86b70fe_module_loader`
  - `result`: `pass` (`executed_count: 1`, 0.02s)
  - `environment_id`: `windows_x86_64`, `execution_mode`: `rust_cargo_test`, `backend`: `rust_seed`, `stage`: `seed`, `source_sha`: `e86b70fe8d1c`, `artifact_digest`: `none`
- **Blocking Reasons (`closable: NO`):**
  1. No prebuilt `simple_compiler-*.exe` exists in `target/debug/deps` or `target/release/deps` (and cached `2026-12-10` artifacts predate `1fc850ec7ec`), so the requested `TEMP`/`TMP`-under-unrelated-source-tree re-run of `project_import_from_importer_outside_any_project_resolves_via_cwd_project_root --exact --nocapture` could not run without a prohibited Rust rebuild.
  2. No SSpec counterpart exists in `test/`, and the bug remains `status=verification_pending` under open blocker `blk_w4_win_module_loader_sspec_pair` (`Author or link distinct reproducer + prevention _spec.spl close_evidence pair (Rust unit test verified passing on Windows)`).

### 3. TODO 1349 (`module_resolver` TEMP Unicode + spaces below `src`) — `closable: NO`

- **Linked Bug:** `doc/08_tracking/bug/db/module_resolver_test_single_file_mode_assert_fails_win_2026-12-13.sdn` (`status: verification_pending`).
- **Source Stability:** `git diff e86b70fe8d1c..HEAD -- src/compiler_rust/compiler/src/module_resolver/mod.rs src/compiler_rust/compiler/src/fs_probe.rs` is empty.
- **Recorded Rust Unit Test Receipt:**
  - `criterion_id`: `w4_module_resolver_win_cargo_lib`
  - `receipt_id`: `laneb_win_e86b70fe_module_resolver`
  - `result`: `pass` (`executed_count: 2`, 0.01s)
  - `environment_id`: `windows_x86_64`, `execution_mode`: `rust_cargo_test`, `backend`: `rust_seed`, `stage`: `seed`, `source_sha`: `e86b70fe8d1c`, `artifact_digest`: `none`
- **Blocking Reasons (`closable: NO`):**
  1. No prebuilt `simple_compiler-*.exe` exists in `target/debug/deps` or `target/release/deps` (and cached `2026-12-10` artifacts predate `1fc850ec7ec` and `8f910730001`), so the requested Unicode-with-spaces `TEMP`/`TMP` re-run of `module_resolver::tests::test_single_file_mode --nocapture` could not run without a prohibited Rust rebuild.
  2. No SSpec counterpart exists in `test/`, and the bug remains `status=verification_pending` under open blocker `blk_w4_win_module_resolver_sspec_pair` (`Author or link distinct reproducer + prevention _spec.spl close_evidence pair (Rust unit test verified passing on Windows)`).

### 4. TODO 1370 (`pipeline_execution` single-file temp project hint) — `closable: YES`

- **Linked Bug:** `doc/08_tracking/bug/db/pipeline_execution_single_file_project_hint_temp_sources_fails_win_2026-12-13.sdn` (`status: fixed`, `disposition: fixed`, `decided_at: 2026-12-18`, `decided_by: rel100-bug-parallel-l5-seed-cargo`).
- **Source Stability:** `git diff 16f1570a2343be32a3560430098a8300d15b1d64..HEAD -- src/compiler_rust/compiler/src/pipeline/execution.rs` is empty.
- **Recorded Receipts in Linked Bug:**
  - `crit_rust_single_file_hint` / `rcpt_win_cargo_20261218`: `pass` (`executed_count: 3`; `native_single_file_project_hint_only_applies_to_temp_sources` 1/1 and `single_file_hint` 2/2 PASS on `windows-x86_64`, `rust_cargo_test`, `rust_seed`, `seed`, `source_sha: 16f1570a2343be32a3560430098a8300d15b1d64`, `artifact_digest: cargo-target-l5/debug/deps`).
  - `crit_seed_temp_hint_specs` / `rcpt_win_seed_specs_20261218`: `pass` (`executed_count: 4`; `seed_jit_temp_project_hint_source_spec.spl` 1/1 and `seed_single_file_temp_project_hint_prevention_spec.spl` 3/3 PASS on `windows-x86_64`, `interpreter`, `interpreter`, `seed`, `source_sha: 2be8b757333f6bf60ed29a1e8e64637d9394c181`, `artifact_digest: sha256:4f069b430928d084d80f3ba4b7f5af9ad700d2e511ecf977fe83eb88bdcb3791`).
- **Fresh SSpec Runs (`d0816f32fa730b03851892c56c85e3d73c30720b`, `--mode=interpreter`, `sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `SIMPLE_SEED_CLOSURE_BIN` set):**
  - `test/01_unit/compiler/bootstrap/seed_jit_temp_project_hint_source_spec.spl`: `1 total, 1 passed, 0 failed` (`outcome=OK`, `EXIT=0`)
  - `test/01_unit/compiler/bootstrap/seed_single_file_temp_project_hint_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`outcome=OK`, `EXIT=0`, including live `SEED_BIN run <temp_probe.spl>`)
- **Blocker Resolution (`blk_todo1370_win_temp_project_hint`):**
  - `blk_todo1370_win_temp_project_hint` in `doc/08_tracking/todo/todo_db.sdn` (`2026-12-15`, `dependency: todo:919`) is satisfied/superseded for `todo:1370`: `native_single_file_project_hint` exists exclusively in `src/compiler_rust/` (`component_id: toolchain.bootstrap_seed`, `stage: seed`) and not in Stage-4 pure-Simple `src/compiler/`. `lane-5` rebuilt the Windows seed (`sha256:4f069b430928d084d80f3ba4b7f5af9ad700d2e511ecf977fe83eb88bdcb3791`) on `2026-12-18`, passed `cargo test` (`3/3`) and both SSpecs (`4/4`), and closed the linked bug `fixed`.
