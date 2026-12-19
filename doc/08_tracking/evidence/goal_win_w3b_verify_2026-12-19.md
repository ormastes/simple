# Windows SPipe `/goal` Campaign — Wave 3b Windows Verification Evidence (2026-12-19)

- **Lane / Branch:** `work/goal-win-w3-win-verify-20261219` (worktree `C:/dev/wt-goal-w3-win-verify`)
- **Base SHA (`origin/release/1.0.0`):** `f7798e478f4`
- **Host:** `DESKTOP-VMF96U6` (`windows_x86_64`, `C:` + `D:` drives)
- **Windows Seed Binary (`SIMPLE_BIN`):** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
  - **Version:** `Simple Language v1.0.0-rc.1` (`build-commit: 3643a5c531ad38988479da82b235f8fcdf310e7d`)
  - **SHA-256:** `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
  - **Library Root:** `SIMPLE_LIB=C:/dev/wt-goal-w3-win-verify/src`
- **C / Python Tooling on Host:**
  - `x86_64-w64-mingw32-clang` (`C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin`, Clang 23)
  - `python` (`C:/dev/tool/Python312/python.exe`, `PYTHONUTF8=1`)
- **Stage-4 Windows MSVC Binary Status:** `bin/release/x86_64-pc-windows-msvc/simple.exe` is still absent on this host (still being built by W2-2; `C:/dev/simple/bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe` is an older `2026-12-15` `simple-bootstrap 1.0.0-rc.1` binary).
- **`doc/08_tracking/todo/todo_db.sdn`:** Read-only (untouched per lane constraint).

---

## Summary Table

| Item | Target / Shard | Outcome | Seed / Host Verdict | Remaining Stage-4 / Online Gate |
|---|---|---|---|---|
| 1 (`ctx_capture_truncation`) | `doc/08_tracking/bug/db/2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout.sdn` | **`verification_pending`** (kept per `blk_step4_ctx_tip_win_specs`; receipts appended & resealed) | **15/15 PASS** across all 4 specs (`4/4`, `2/2`, `4/4`, `5/5`) on `SIMPLE_BIN` `--mode=interpreter` | Needs rebuilt tip Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` |
| 2a (`TODO 936`) | `test/03_system/check/windows_hir_v4_job_object_acceptance_spec.spl` | **4/5 PASS, 1/5 FAIL** on `SIMPLE_BIN`; C selfcheck **PASS**; fixed `observation_v4.spl` | Live `JOB_OBJECT_RETIRE` / memory-clamp spec suite **PASS**; C selfcheck `PASS: 0 failure(s)`; 3 unit/prevention specs **10/10 PASS**; native probe **PASS**; `check` + `--version` stderr failed on Rust seed | Needs Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` (`WINDOWS_HIR_V4_HOST_BINARY`) for clean `--version` stderr and pure-Simple `check` |
| 2b (`TODO 948`) | `test/03_system/check/windows_host_v234_live_acceptance_spec.spl` | **3/5 PASS, 2/5 FAIL** on `SIMPLE_BIN` | Static/fail-closed `3/3 PASS`; `3/4` qualification sub-specs PASS (`windows_host_identity_v1_spec`, `windows_service_logon_namespace_v1_spec`, `host_primary_service_v5_refusal_spec`); `windows_managed_stream_cleanup_v2_spec` **0/2 FAIL** (seed `3643a5c531a` predates `438cd1ed9b6` `rt_windows_pty_owner_thread_guard_v1`); `check` + `--version` stderr failed on Rust seed | Needs Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` (`SIMPLE_WINDOWS_HOST_V234_BINARY`) |
| 2c (`TODO 1245`) | `doc/08_tracking/bug/db/msvc_multidrive_retention_loses_stage2_evidence_2026_11_30.sdn` | **`verification_pending`** (kept per `blk_w2_multidrive_ci_todo1245`; receipts appended & resealed) | `test_retain_windows_msvc_bootstrap.py`: **31 executed PASS, 2 skipped** (`0.748s`); repro/prev specs **2/2 PASS** (`1/1`, `1/1`); local `D:`/`C:` cross-drive `describe` + `collect --mode critical|payload` **PASS (exit 0)** | Online GH Actions hosted cross-drive (`D:`/`C:`) `producer_only` upload gate |
| 2d (`TODO 1321`) | `doc/08_tracking/bug/db/deployed_selfhost_env_set_miscompile_segv_2026-07-14.sdn` | **`verification_pending`** (receipt appended & resealed); fixed `text_extern_abi_ptr_len_registry_spec.spl` | `check-env-runtime-abi.shs` source **PASS**; `rt_bootstrap_c_lane_fs_env_selfcheck.c` **11/11 PASS** (rc=77 POSIX skip); `text_extern_abi_ptr_len_registry_spec.spl` **5/5 PASS** (after explicit `BlockId` import); `env_runtime_abi_lowering_spec.spl` **1/1 PASS**; native-build `env_runtime_abi_roundtrip.spl` (`SIMPLE_NATIVE_BUILD_RUST=1`) **PASS** | Linux x86-64 Phase 4 full CLI + issue #497 packaged release asset + Windows Phase 4 binary |
| 2e (`TODO 1350`) | `doc/08_tracking/bug/db/msvc_private_pin_gitlink_native_reparse_2026_11_30.sdn` | Preserved **`closed`** (upstream PR #18521) | `materialize-symlinks-windows.shs --selftest` **PASS**; `windows_checkout_placeholder_contract_test.shs` **PASS**; `bootstrap-pin-archive.shs --selftest` **11/11 PASS**; `private_windows_gitlink_{repro,prevention}_spec.spl` **3/3 PASS** (`1/1`, `2/2`); `msvc_private_pin_gitlink_prevention_spec.spl` **2/2 PASS**; `msvc_private_pin_gitlink_reproducer_spec.spl` **0/1 FAIL** (host lacks `C:/Program Files/Git/cmd/git.exe`) | Online GH Actions `producer_only` dispatch on `.spipe/spipe` (`TODO 1350`) |
| 3 (`TODO 1568`) | `doc/08_tracking/bug/db/windows_mcp_native_build_blocked_at_hir_entry_2026-09-01.sdn` | **`open`** (fresh probe evidence + concrete `bug_blockers` recorded & resealed) | Under `SIMPLE_NATIVE_BUILD_RUST=1`: default workers **28s wall** (`compiled=443 failed=0`, `main_dispatch.spl` `hir=2.29s`/`2.5s wall`, `sha1.spl` `hir=0.12s`/`0.4s wall`); `--threads 4` **43s wall** (`compiled=443 failed=0`, `main_dispatch.spl` `hir=1.50s`/`1.7s wall`); `mcp_def.exe --version` -> `Simple MCP Server v4.0.0` (`rc=0`) | Verify non-Rust pure-Simple Stage-4 MSVC `native-build` of `src/app/mcp/main.spl` (`blk_w3b_win_mcp_stage4_native_build`) |

---

## Detailed Verification Log

### 1. `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`
- Commands (`SIMPLE_BIN=C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`, `SIMPLE_LIB=C:/dev/wt-goal-w3-win-verify/src`):
  - `"$SIMPLE_BIN" test test/01_unit/app/mcp/ctx_capture_truncation_spec.spl --mode=interpreter` -> **4 total, 4 passed, 0 failed** (`EXIT=0`)
  - `"$SIMPLE_BIN" test test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl --mode=interpreter` -> **2 total, 2 passed, 0 failed** (`EXIT=0`)
  - `"$SIMPLE_BIN" test test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl --mode=interpreter` -> **4 total, 4 passed, 0 failed** (`EXIT=0`)
  - `"$SIMPLE_BIN" test test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl --mode=interpreter` -> **5 total, 5 passed, 0 failed** (`EXIT=0`)
- Disposition: Appended `bug_investigation_logs` row `5` and 4 `bug_acceptance_receipts` (`w3b_20261219_ctx_*`). Kept `status=verification_pending` per `blk_step4_ctx_tip_win_specs` because rebuilt tip Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` is still pending W2-2.

### 2. `TODO 936` — Windows HIR V4 Job Object Acceptance
- Live acceptance spec:
  - `WINDOWS_HIR_V4_HOST_BINARY="$SIMPLE_BIN" "$SIMPLE_BIN" test test/03_system/check/windows_hir_v4_job_object_acceptance_spec.spl --mode=interpreter`
  - Verdict: **5 total, 4 passed, 1 failed** (`EXIT=1`):
    - PASS: `pins Process Observation V4 capability and JobObject schema markers`
    - PASS: `pins pure-Simple Windows JobObject suspended-exec and memory-limit decode owners`
    - PASS: `fails closed when WINDOWS_HIR_V4_HOST_BINARY is empty or missing`
    - PASS: `verifies live Windows suspended exec, JOB_OBJECT_RETIRE, and memory-limit decode` (`shard_mem_clamp_spec.spl`, `windows_capacity_headroom_spec.spl`, `pure_job_container_v1_spec.spl`)
    - FAIL: `type-checks V4 JobObject and HIR owner modules on live Windows host candidate` — Rust seed `--version` prints bootstrap warning to `stderr` (`expect(ver_err).to_equal("")` fails), and Rust seed `check` fails on `observation_v4.spl`, `windows_process_owner.spl` (`no method 'lower' found`), and `worker_hir_owner_v1.spl:64` (`unresolved name: tree_kib`).
- Win32 C selfcheck:
  - `x86_64-w64-mingw32-clang -O0 -Wall -Wextra -Isrc/runtime -Isrc/runtime/include src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c src/runtime/runtime_process_owned.c -o build/tmp/pov4w_selfcheck.exe && ./build/tmp/pov4w_selfcheck.exe`
  - Output: `PASS: 0 failure(s)`, `CC_936=0`, `RUN_936_C=0`.
- In-tree fix (`src/lib/common/process/observation_v4.spl:125-134`):
  - Fixed `missing = missing.push(...)` -> `missing.push(...)` (in Simple, `Array.push` mutates in-place and returns `()`).
  - Verified unit/prevention specs on `SIMPLE_BIN` `--mode=interpreter`:
    - `test/01_unit/lib/common/process_observation_capability_gap_v4_spec.spl`: **5 total, 5 passed, 0 failed** (`EXIT=0`)
    - `test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl`: **2 total, 2 passed, 0 failed** (`EXIT=0`)
    - `test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl`: **3 total, 3 passed, 0 failed** (`EXIT=0`)
  - Verified native compilation & execution (`SIMPLE_NATIVE_BUILD_RUST=1 "$SIMPLE_BIN" native-build --source src/lib --entry-closure` calling `process_observation_monitor_group_gap_v4(0)`): `8 compiled, 0 failed` (`6.8s`), binary printed `pinned-cwd,exact-env,absolute-deadline,wait4,two-phase-collect,executable-pin,exec-proof,process-group-retire` (`EXIT=0`).
- Stage-4 gap: `type-checks V4 JobObject and HIR owner modules on live Windows host candidate` still requires Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` (`WINDOWS_HIR_V4_HOST_BINARY`).

### 3. `TODO 948` — Windows Host v2/v3/v4 Live Acceptance
- Live acceptance spec:
  - `SIMPLE_WINDOWS_HOST_V234_BINARY="$SIMPLE_BIN" "$SIMPLE_BIN" test test/03_system/check/windows_host_v234_live_acceptance_spec.spl --mode=interpreter`
  - Verdict: **5 total, 3 passed, 2 failed** (`EXIT=1`):
    - PASS: `pins orchestrator primary service v5 and geometry/connection/attach owners`
    - PASS: `pins Windows v2/v3/v4 identity, logon namespace, admission, and stream owners`
    - PASS: `fails closed when SIMPLE_WINDOWS_HOST_V234_BINARY is empty or missing`
    - FAIL: `type-checks Windows host v2/v3/v4 and primary service v5 modules on live candidate` — Rust seed `--version` writes bootstrap warning to `stderr`, and Rust seed `check` exited 1 on `host_primary_service_v5.spl`, `host_primary_geometry_service_v2.spl`, `windows_primary_connection_admission_v2.spl` (`windows_managed_stream_owner_v2.spl` exited 0).
    - FAIL: `runs Windows host v2/v3/v4 and primary service qualification specs on live candidate` — `windows_host_identity_v1_spec.spl`, `windows_service_logon_namespace_v1_spec.spl`, and `host_primary_service_v5_refusal_spec.spl` passed, while `windows_managed_stream_cleanup_v2_spec.spl` failed **0/2** with `called unwrap on Err: Windows IO owner thread binding unavailable or poisoned; native ownership retained` (because seed `3643a5c531a` predates `438cd1ed9b6` implementing `rt_windows_pty_owner_thread_guard_v1` in `src/compiler_rust/runtime/src/value/sffi/process_environment_v1.rs`).
- Stage-4 gap: Requires Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` (`SIMPLE_WINDOWS_HOST_V234_BINARY`) with clean `--version`, pure-Simple `check`, and real `rt_windows_pty_owner_thread_guard_v1`.

### 4. `TODO 1245` — `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30`
- `PYTHONUTF8=1 python -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py -v`:
  - `Ran 33 tests in 0.748s — OK (skipped=2)` (31 executed PASS; skipped `test_payload_falls_back_from_dangling_admitted_stage2` on nt symlink privilege and `test_seed_transport_normalizes_relative_and_absolute_paths` where `C:/Program Files/Git/bin/bash.exe` is absent).
- `"$SIMPLE_BIN" test test/01_unit/scripts/msvc_multidrive_retention_reproducer_spec.spl --mode=interpreter`: **1 total, 1 passed, 0 failed** (`EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/scripts/msvc_multidrive_retention_prevention_spec.spl --mode=interpreter`: **1 total, 1 passed, 0 failed** (`EXIT=0`).
- Local cross-drive (`D:/tmp_w3b_msvc_ret_*` workspace vs `C:/Users/.../Temp/tmp_w3b_msvc_ret_*` build/evidence/pinned/cache) `python scripts/check/retain-windows-msvc-bootstrap.py describe` (`EXIT=0`), `collect --mode critical` (`EXIT=0`), `collect --mode payload` (`EXIT=0`): retained `stage2-compiler-tests.log`, `matrix/verification/summary.env`, `stage2/.../simple.exe`, `stage2-admitted/simple.exe`, `windows-stage3-planner-admission-v2.env`, `controller/ctrl.sdn`, `evidence_root/storage-authority.sdn`, and `retention.sdn` as ordinary files.
- Shard status: Kept `verification_pending` per `blk_w2_multidrive_ci_todo1245` (online GH Actions cross-drive `D:`/`C:` `producer_only` upload gate).

### 5. `TODO 1321` — `deployed_selfhost_env_set_miscompile_segv_2026-07-14`
- `sh scripts/check/check-env-runtime-abi.shs`: `env_runtime_abi_source=pass`, `EXIT=0`.
- `x86_64-w64-mingw32-clang` (`-DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE=1 -DSIMPLE_TEST_CORE_RUNTIME=1` against `runtime_native.c`, `runtime_legacy_core.c`, `runtime_process.c`, `runtime_memory.c`, `runtime_simd_dispatch.c`, `runtime_simd_utf8.c`, `runtime_process_owned.c`, `runtime_memtrack.c`, `runtime_process_tree.c`):
  - `src/runtime/test/rt_bootstrap_c_lane_fs_env_selfcheck.c --env-only`: **9/9 ok** (`EXIT=0`).
  - Full `rt_bootstrap_c_lane_fs_env_selfcheck.c`: **11/11 Windows env/embedded-NUL/boxed-env checks ok** (POSIX-only tail skipped on Windows, `EXIT=77`).
- In-tree fix (`test/01_unit/compiler/backend/text_extern_abi_ptr_len_registry_spec.spl`):
  - Initially failed with `error: semantic: ambiguous type BlockId: defined in .../50.mir/mir_instruction_support.spl, .../70.backend/backend/mir_test_builder_full.spl`.
  - Added explicit `use compiler.mir.mir_data.{BlockId}`.
  - Re-run: `"$SIMPLE_BIN" test test/01_unit/compiler/backend/text_extern_abi_ptr_len_registry_spec.spl --mode=interpreter` -> **5 total, 5 passed, 0 failed** (`EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/compiler/backend/env_runtime_abi_lowering_spec.spl --mode=interpreter`: **1 total, 1 passed, 0 failed** (`EXIT=0`).
- Native-build roundtrip probe: `SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NO_STUB_FALLBACK=1 "$SIMPLE_BIN" native-build test/01_unit/compiler/backend/fixtures/env_runtime_abi_roundtrip.spl -o build/tmp/env_probe/probe.exe` -> `NB_BUILD_RC=0` (725 KB), `./build/tmp/env_probe/probe.exe` printed `env-runtime-abi-round-trip=pass` (`NB_RUN_RC=0`). (Note: `sh scripts/check/check-env-runtime-abi.shs --native-build "$SIMPLE_BIN"` fails on Windows with `probe exited 124` without `SIMPLE_NATIVE_BUILD_RUST=1`, and writes `-o "$build_dir/probe"` without `.exe` suffix on Windows.)
- Shard status: Appended `w3b_20261219` log + `w3b_20261219_fs_env_nul_c` receipt; kept `verification_pending` awaiting Linux x86-64 Phase 4 full CLI + issue #497 packaged release asset and Windows Phase 4 binary.

### 6. `TODO 1350` — `msvc_private_pin_gitlink_native_reparse_2026_11_30`
- `sh scripts/setup/materialize-symlinks-windows.shs --selftest`: **PASS** (`0 failed`, `EXIT=0`).
- `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`: **PASS** (`EXIT=0`).
- `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest`: **PASS** (`11 selftest assertion(s) checked`, `EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/scripts/private_windows_gitlink_repro_spec.spl --mode=interpreter`: **1 total, 1 passed, 0 failed** (`EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/scripts/private_windows_gitlink_prevention_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed** (`EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/scripts/msvc_private_pin_gitlink_prevention_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed** (`EXIT=0`).
- `"$SIMPLE_BIN" test test/01_unit/scripts/msvc_private_pin_gitlink_reproducer_spec.spl --mode=interpreter`: **1 total, 0 passed, 1 failed** (`EXIT=1`; host-specific path mismatch because `scripts/check/fixtures/private-windows-gitlink-owner.py` hardcodes `C:/Program Files/Git/cmd/git.exe` while Git on `DESKTOP-VMF96U6` is at `C:/dev/tool/Git/`).
- Preserved upstream PR #18521 `closed` state on `msvc_private_pin_gitlink_native_reparse_2026_11_30.sdn`.

### 7. `TODO 1568` — `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01`
- Bounded timing probes (`timeout -k 5s 180s`, `SIMPLE_NATIVE_BUILD_RUST=1`, `SIMPLE_NATIVE_FILE_TIMING=1`, fresh `SIMPLE_CACHE_SCOPE` per run):
  - **Probe A (default workers):**
    - `PROBE_DEF_RC=0`, `ELAPSED_S=28` (`12.7s compile + 8.5s link = 21.2s total`), `compiled=443 reused=0 failed=0`, output `build/tmp/probe_1568/mcp_def.exe` (10,433 KB).
    - `src/app/mcp/main_dispatch.spl`: `parse=0.01s pre_hir=0.08s hir=2.29s mir=0.01s mir_qualify=0.01s mir_post=0.00s codegen=0.10s wall=2.5s cpu=2.2s`.
    - `src/lib/common/crypto/sha1.spl`: `parse=0.00s pre_hir=0.09s hir=0.12s mir=0.03s codegen=0.15s wall=0.4s cpu=0.3s` (0 E1003 errors).
    - Smoke run: `./build/tmp/probe_1568/mcp_def.exe --version` -> `Simple MCP Server v4.0.0` (`EXIT=0`).
  - **Probe B (`--threads 4`):**
    - `PROBE_T4_RC=0`, `ELAPSED_S=43` (`27.6s compile + 7.6s link = 35.2s total`), `compiled=443 reused=0 failed=0`, output `build/tmp/probe_1568/mcp_t4.exe` (10,433 KB).
    - `src/app/mcp/main_dispatch.spl`: `parse=0.01s pre_hir=0.04s hir=1.50s mir=0.03s mir_qualify=0.01s mir_post=0.00s codegen=0.12s wall=1.7s cpu=1.7s`.
    - `src/lib/common/crypto/sha1.spl`: `hir=0.03s wall=0.1s cpu=0.1s` (0 E1003 errors).
- Conclusion: Neither `sha1.spl:312` E1003 nor the 32-worker HIR CPU inflation on `main_dispatch.spl` reproduces under `SIMPLE_NATIVE_BUILD_RUST=1` (closure shrank from 915 to 443 modules and default workers completed in 28s wall). Kept shard `open` with concrete blocker `blk_w3b_win_mcp_stage4_native_build` awaiting non-Rust Stage-4 MSVC `native-build` verification of `src/app/mcp/main.spl`.
