# Goal-Win W5-Stage2 Verification Report (2026-12-20)

- **Worktree:** `C:/dev/wt-goal-w5-stage2-verify`
- **Branch:** `work/goal-win-w5-stage2-verify-20261220` (from `origin/release/1.0.0` `6cbdf3d26a7`)
- **Stage-2 Binary (`P2_EXE`):** `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase2/simple.exe`
  - **Version:** `Simple v1.0.0-rc.1`
  - **Artifact SHA-256:** `11d6765ab9318ccfa0fc4f8e989cf51d6caf9d8072761530c2108e7aa2373b18`
  - **Source SHA:** `d02c73f85f4` (`git merge-base --is-ancestor d02c73f85f4 HEAD` = `0`)
  - **Runtime config:** `SIMPLE_LIB=C:/dev/wt-goal-w5-stage2-verify/src`, `SIMPLE_CACHE_ROOT=C:/dev/wt-goal-w5-stage2-verify/build/w5_cache`, `--threads 1` for native builds, `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin` prepended to `PATH`.
- **Binary Capability Note:** `P2_EXE` is a slim-core Stage-2 MSVC binary (`core_host_slim`); `P2_EXE test` exits `2` (`CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`), so specs were executed via `P2_EXE run` (`SIMPLE_EXECUTION_MODE=interpreter`) and native probes via `P2_EXE native-build --threads 1`.

## Summary Table

| # | Bug Shard | Verdict | Final Status | Reason / Blocker |
|---|-----------|---------|--------------|------------------|
| 1 | `armv7_windows_backend_plugin_target_rejected_2026_10_26.sdn` | Deferred | `open` | Fails `check-cross-target-link.shs` (`rc=2`) and direct `native-build --target armv7-w64-mingw32` (`rc=1`, `llc` crash `0xC000001D` CodeView CPUType + `--profile=release` `cold-object-format-invalid`); `blk_w3_armv7_rebuilt_llvm_compiler` |
| 2 | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout.sdn` | Deferred | `verification_pending` | `P2_EXE run ctx_capture_truncation_spec.spl` (`rc=1`) and `ctx_capture_truncation_prevention_spec.spl` (`rc=1`, `unbound extern function: rt_process_run_owned_observed_bounded_value`); `blk_step4_ctx_tip_win_specs` |
| 3 | `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16.sdn` | Deferred | `verification_pending` | Requires Stage-4 full CLI (`P2_EXE test` `rc=2`), `resource_governor_avail_fallback_spec.spl` AV `0xC0000005` (`rc=-1073741819`); `blk_w3_stage4_msvc_cli` |
| 4 | `stage2_new3_native_build_worker_av_c01_2026-11-07.sdn` | **CLOSED** | `closed` | All Stage-2 smoke & unit acceptance criteria PASS on `P2_EXE`; added `stage2_text_optional_unwrap_byte_at_spec.spl` (`3/3 PASS`) paired with `option_text_unwrap_pointer_spec.spl` (`1/1 PASS`) |
| 5 | `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07.sdn` | Deferred | `verification_pending` | Requires Stage-4 full CLI (`P2_EXE test` `rc=2`), `interpreter_mcdc_child_probe.spl` `E-SFFI-TIME-003` (`rc=1`); `blk_w3_mcdc_stage4_cli` |
| 6 | `windows_core_http_client_unavailable_2026_10_27.sdn` | Deferred | `verification_pending` | Link completeness PASS (`rc=0`, 384 symbols), but `windows_core_http_client_provider_spec.spl` `unbound extern function: rt_http_request_v2` (`rc=1`) and native `http_probe.exe` fails 9/15 checks (`rc=1`); `blk_w2_devhub_sigv4_accept` |
| 7 | `coordinator_per_child_blocking_probe_16ms_round_2026-12-16.sdn` | Deferred | `verification_pending` | C IOCP selfcheck PASS (`rc=0`, 40/40), but `process_poll_exit_v1_spec.spl` fails `1/4` (`Expected 40, got 1`, `rc=1`) and `rt_driver_submit_child_exit` unbound in interpreter; `blk_w3_rebuilt_win_child_exit` |
| 8 | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16.sdn` | Deferred | `verification_pending` | C selfcheck PASS (`0 failure(s)`), unit specs PASS (`2/2`, `3/3`), but `P2_EXE` HIR warmup pool still refused before spawn (`--msvc` rejected `rc=1`; clean `EnvironmentVariables.Clear()` still rejected `unsupported HIR worker environment key: MSYS`, `rc=1`); `blk_win32_pov4_stage2_rebuild` |
| 9 | `phase2_one_thread_mir_admission_frontend_share_2026-12-15.sdn` | Deferred | `verification_pending` | Shell policy tests PASS (`134/134`), `shard_mem_clamp_spec.spl` FAIL (`unbound extern function: rt_host_memory_headroom_bytes_v1`, `rc=1`); requires live Phase-2 `--mingw` 1-thread run (`blk_w1_phase2_mingw_1t`) |
| 10 | `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16.sdn` | Deferred | `verification_pending` | Policy scripts (`134/134`, `21/21`) and repro/prevention specs (`2/2`, `2/2`) PASS on `P2_EXE`; requires live 1-thread Phase-2 `compiler_cli_build file -> obj` row (`blk_w2_phase2_live_row`) |
| 11 | `windows_bootstrap_cmp_authority_missing.sdn` | Deferred | `verification_pending` | `bootstrap_compare_files_test.shs` PASS (`rc=0`), `P2_EXE` specs fail `no match arm matched at :0:0` in `std.io_runtime.process_run` (`rc=1`); requires live Stage-3 MSVC incremental bootstrap (`blk_w2_live_msvc_incr_boot`) |
| 12 | `windows_materialized_consumer_head_inventory_bound_2026-11-08.sdn` | Deferred | `verification_pending` | `check-materialized-consumer-output-bounds-windows.shs` selftest (2) & full (`OK 4 0`) PASS, `P2_EXE` specs fail `no match arm matched at :0:0` (`rc=1`); requires canonical MSVC seed bootstrap (`blk_w2_canonical_msvc_consumer`) |
| 13 | `windows_native_checkout_symlinks_materializer_contract_2026_10_12.sdn` | Deferred | `verification_pending` | `materialize-symlinks-windows.shs --selftest` & `windows_checkout_placeholder_contract_test.shs` PASS, `P2_EXE` specs fail (`command not found: powershell.exe` / `no match arm matched at :0:0`, `rc=1`); requires Stage-3 materializer gate (`blk_w2_mat_unit_and_stage3`) |
| 14 | `windows_stage_runnable_pe_admission_2026-11-07.sdn` | Deferred | `verification_pending` | `check-stage-binaries-runnable.shs --selftest` PASS (`14/14`), `P2_EXE` specs fail `no match arm matched at :0:0` (`rc=1`); requires rebuilt Windows GNU/MSVC PE stage binaries (`blk_w4_stage_pe_binaries`) |

## Closed Shard Evidence

### 4. `stage2_new3_native_build_worker_av_c01_2026-11-07` (`closed`)

- **Reproducer `_spec.spl`:** `test/01_unit/compiler/mir/stage2_text_optional_unwrap_byte_at_spec.spl` (`3 total, 3 passed, 0 failed`, `rc=0`)
- **Prevention `_spec.spl`:** `test/01_unit/compiler/mir/option_text_unwrap_pointer_spec.spl` (`1 total, 1 passed, 0 failed`, `rc=0`)
- **Additional unit spec:** `test/01_unit/compiler/50.mir/optional_text_unwrap_nul_spec.spl` (`3 total, 3 passed, 0 failed`, `rc=0`)
- **Native Stage-2 smokes (`check-native-smoke-fixture.shs --bin P2_EXE --build-arg --threads --build-arg 1`):**
  - `test/04_smoke/native_text_optional_unwrap_byte_at.spl` (`--expect "PASS text_optional_unwrap_byte_at"`): `PASS — 1 fixture(s) built natively and run, rc 0, stdout matches` (`0` AV)
  - `test/04_smoke/bootstrap_hello_world.spl` (`--expect "hello"`): `PASS — 1 fixture(s) built natively and run, rc 0, stdout matches`
- **Tracking v2 & CU-015:** `bugs_active` set to `status=closed`, `updated_at=2026-12-19`, `bug_disposition=fixed`, `bug_closure=fixed, closed, 2026-12-19`, `bug_effort=not_applicable`, `bug_blockers` cleared, `doc/08_tracking/bug/stage2_new3_native_build_worker_av_c01_2026-11-07.md` updated to `Status: FIXED`, and `close_evidence` recorded in `bug_investigation_logs`.

## Deferred / Stage-3 & Stage-4 Shards Detail

1. **`armv7_windows_backend_plugin_target_rejected_2026_10_26` (`open`):**
   - `sh scripts/check/check-cross-target-link.shs --selftest`: `PASS — 10 selftest fixture(s) checked, 0 failures` (`rc=0`).
   - `sh scripts/check/check-cross-target-link.shs --bin $P2_EXE --target armv7-w64-mingw32`: `FAIL — 1 target(s) checked, failed: armv7-w64-mingw32:rc=2` (`SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout` on `/tmp` scratch entry).
   - Direct `P2_EXE native-build --threads 1 --source test/04_smoke --entry test/04_smoke/bootstrap_hello_world.spl --target armv7-w64-mingw32`: `FAIL` (`rc=1`, `llc produced object without recognized magic`; running `llc` on `message.module.ll` crashes `0xC000001D` `rc=132` with `LLVM ERROR: target architecture doesn't map to a CodeView CPUType` on `armv7-w64-windows-gnu` + `!llvm.dbg.cu`).
   - Direct `P2_EXE native-build --threads 1 --profile=release ... --target armv7-w64-mingw32`: `FAIL` (`rc=1`, `cold-object-format-invalid` on emitted `LLVM IR bitcode` `42 43 c0 de`).

2. **`2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` (`verification_pending`):**
   - `P2_EXE run test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `FAIL` (`rc=1`).
   - `P2_EXE run test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: `FAIL` (`rc=1`, `Interpret error ... unbound extern function: rt_process_run_owned_observed_bounded_value (no runtime binding) at :21:8`).

3. **`simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` (`verification_pending`):**
   - `P2_EXE test --mode=interpreter ...`: `FAIL` (`rc=2`, `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`).
   - `P2_EXE run test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`: crashed (`rc=-1073741819` / `0xC0000005` in HIR lowering of `app.test_runner.nogc_sync_mut.resource_governor`).

5. **`test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` (`verification_pending`):**
   - `P2_EXE test`: `FAIL` (`rc=2`, `CORE-E-OPTIONAL-TOOL`).
   - `P2_EXE run test/fixtures/test_runner/interpreter_mcdc_child_probe.spl --mcdc-probe-mode=on --mcdc-probe-failure=0 --mcdc-probe-binary=$P2_EXE --mcdc-probe-sha256=$P2_SHA256`: `FAIL` (`rc=1`, `panic: E-SFFI-TIME-003: monotonic microsecond clock provider failed`).

6. **`windows_core_http_client_unavailable_2026_10_27` (`verification_pending`):**
   - `sh scripts/check/check-runtime-link-completeness.shs --jobs 2 --windows-http-fixture --windows-process-fixtures`: `PASS` (`rc=0`, `rt_http_winhttp_loopback_selfcheck: PASS`, `WINDOWS_ASYNC_STDIO_PASS`, `384 distinct required runtime symbol(s) checked (4605 defined, 0 missing)`).
   - `P2_EXE run test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl`: `FAIL` (`rc=1`, `unbound extern function: rt_http_request_v2 (no runtime binding)`).
   - `P2_EXE native-build --threads 1 test/04_smoke/http_client_core_native_probe.spl` built `build/w5_http_probe/http_probe.exe` (`rc=0`, 79 modules), which failed `9/15` checks (`HTTP client core: 15 checks, 9 failures`, `rc=1`, all 8 HTTP transport checks + `transport error preservation`) against a local Python HTTP loopback server.

7. **`coordinator_per_child_blocking_probe_16ms_round_2026-12-16` (`verification_pending`):**
   - `runtime_async_child_exit_selfcheck.c` (llvm-mingw clang): `PASS` (`rc=0`, IOCP `40/40`, 0 dupes).
   - `P2_EXE run test/01_unit/lib/nogc_sync_mut/io/process_poll_exit_v1_spec.spl`: `FAIL 1/4` (`rc=1`, `it probes 8 running children x 5 rounds ... Expected 40, got 1`); `rt_driver_submit_child_exit` unbound in `interpreter_run_abi.spl`.

8. **`win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` (`verification_pending`):**
   - `runtime_process_observation_v4_win32_selfcheck.c` (llvm-mingw clang): `PASS: 0 failure(s)` (`rc=0`).
   - `P2_EXE run test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`).
   - `P2_EXE run test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`rc=0`).
   - Live `P2_EXE native-build --threads 2 --entry-closure --source test/04_smoke --entry test/04_smoke/http_client_core_native_probe.spl` with `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`:
     - With `--msvc`: `[hir-shard] profile admission rejected: unsupported HIR worker option: --msvc` (`rc=1`).
     - Normal PowerShell env: `[hir-shard] profile admission rejected: unsupported HIR worker environment key: =C:, ...` (`rc=1`).
     - Clean `ProcessStartInfo` (`EnvironmentVariables.Clear()`, setting only `PATH`, `SIMPLE_LIB`, `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MINGW_ROOT`): `[hir-shard] profile admission rejected: unsupported HIR worker environment key: MSYS` (`rc=1`, injected by `src/lib/nogc_sync_mut/io/process_ops.spl:1437`).

9. **`phase2_one_thread_mir_admission_frontend_share_2026-12-15` (`verification_pending`):**
   - `phase-c-two-pass-mir-tree-budget-test.shs`: `PASS` (`rc=0`); `tree-rss-policy.shs --selftest`: `PASS — 134 fixture(s) checked` (`rc=0`).
   - `P2_EXE run test/01_unit/app/cli/shard_mem_clamp_spec.spl`: `FAIL` (`rc=1`, `Interpret error ... unbound extern function: rt_host_memory_headroom_bytes_v1 (no runtime binding) at :51:8`).
   - Blocked on `blk_w1_phase2_mingw_1t` (live Phase-2 `--mingw` `BOOTSTRAP_VERIFY_BUILD_THREADS=1` run).

10. **`phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16` (`verification_pending`):**
    - `tree-rss-policy.shs --selftest` (`134/134`), `windows-verification-file-worker-policy-test.shs` (`PASS`), `phase-default-build-mode-file-test.shs` (`21/21` `PASS`), `P2_EXE run windows_phase2_one_thread_file_obj_repro_spec.spl` (`2/2` `PASS`) and `windows_phase2_one_thread_file_obj_prevention_spec.spl` (`2/2` `PASS`).
    - Blocked on `blk_w2_phase2_live_row` (live 1-thread Phase-2 `compiler_cli_build file -> obj` row).

11. **`windows_bootstrap_cmp_authority_missing` (`verification_pending`):**
    - `CC=clang sh test/01_unit/scripts/bootstrap_compare_files_test.shs`: `PASS` (`rc=0`).
    - `P2_EXE run` on `windows_bootstrap_cmp_authority_repro_spec.spl` and `windows_bootstrap_cmp_authority_prevention_spec.spl`: `FAIL` (`rc=1`, `no match arm matched at :0:0` in `std.io_runtime.process_run`).
    - Blocked on `blk_w2_live_msvc_incr_boot`.

12. **`windows_materialized_consumer_head_inventory_bound_2026-11-08` (`verification_pending`):**
    - `check-materialized-consumer-output-bounds-windows.shs --selftest` (`PASS 2`) & full (`PASS OK 4 0`).
    - `P2_EXE run` on `windows_materialized_consumer_bounds_repro_spec.spl` and `windows_materialized_consumer_bounds_prevention_spec.spl`: `FAIL` (`rc=1`, `no match arm matched at :0:0`).
    - Blocked on `blk_w2_canonical_msvc_consumer`.

13. **`windows_native_checkout_symlinks_materializer_contract_2026_10_12` (`verification_pending`):**
    - `materialize-symlinks-windows.shs --selftest` (`PASS`, 0 failed) & `windows_checkout_placeholder_contract_test.shs` (`PASS`).
    - `P2_EXE run` on `materializer_junction_access_spec.spl` (`FAIL`, `Expected 0, got -1 ... command not found: powershell.exe`, `rc=1`) and `windows_symlink_checkout_guard_spec.spl` (`FAIL`, `no match arm matched at :0:0`, `rc=1`).
    - Blocked on `blk_w2_mat_unit_and_stage3`.

14. **`windows_stage_runnable_pe_admission_2026-11-07` (`verification_pending`):**
    - `check-stage-binaries-runnable.shs --selftest`: `PASS` (`14/14`, `rc=0`).
    - `P2_EXE run` on `windows_stage_runnable_pe_repro_spec.spl` and `stage_binary_platform_format_prevention_spec.spl`: `FAIL` (`rc=1`, `no match arm matched at :0:0`).
    - Blocked on `blk_w4_stage_pe_binaries`.
