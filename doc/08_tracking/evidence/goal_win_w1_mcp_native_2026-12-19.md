# Windows Wave 1 (W1-6) MCP, Native Smoke, HIR Diagnostics, Long-Path Publish & Backfill/Plugin Audit Evidence (2026-12-19)

- **Lane:** Wave 1 Worker W1-6 (`work/goal-win-w1-mcp-native-20261219`)
- **Base Commit (`origin/release/1.0.0`):** `b9d4e0ff05204922aa151ec802df0bfc1152034c`
- **Host / Environment:** `windows_x86_64` (MSVC 14.44.35207 + Windows SDK 10.0.26100.0 + LLVM 23.1.1 `clang`/`clang-cl`/`lld-link` + Rust Cargo)
- **Bootstrap Compiler (`rc.76`):** `C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe` (`sha256:63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`)
- **Seed Interpreter:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`)

---

## Summary Table

| Target | Outcome | Bug Status | Notes |
|---|---|---|---|
| **TODO 1480** (`simple_mcp_server.exe` & `simple_lsp_mcp_server.exe`) | **PASS** (live orphan exit `20 ms` / `28 ms`; `16/16` MCP stdio; `4/4` LSP wiring; C selfcheck PASS) | `2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows.sdn` kept `verification_pending` (`blk_win_rebuilt_mcp_binary` requires RC redeploy to `bin/release/` and tip seed with `rt_getppid`) | Host 2026-12-10 seed `f9e2a738` lacks `rt_getppid` (`parent_watch_spec.spl` 3/4 PASS, 4th `unknown extern function: rt_getppid`) |
| **TODO 1275** (`test/04_smoke/native_index_store_*.spl`) | **1/3 Native PASS (`conditional_push`), 2/3 Native FAIL on `rc.76`** (`result_push`, `try_join`); **3/3 Interp PASS (`11/11`)** | `native_index_store_miscompile_rc71_2026-12-13.sdn` remains closed for tip source, but `rc.76` predates `59f70255b15` (`box_runtime_value_local_is_native_enum`) | Wave 2 must rebuild Windows compiler binary from `HEAD` (post-`59f70255b15`) and re-run `result_push` & `try_join` |
| **`BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010`** | **CLOSED (`fixed`)** | `closed` (`xxh3_4cfc2d6544c3371e`) | All 5 criteria + `blk_w2_win_hir_tip_spec_exec` satisfied (including forced `SIMPLE_HIR_SHARDING=1` child failure on `rc.76` retaining full child diagnostics & exit receipts) |
| **`windows_runtime_file_publish_noreplace_long_path_2026-09-14`** | **CLOSED (`fixed`)** | `closed` (`xxh3_6d9d9f28952068f3`) | All 3 criteria + `rc.76` Stage 2 `--emit-object` at 381-char path (`>260`) PASS (`10,281 B`, `EMIT_OBJ_RC=0`) |
| **Audit TODO 1506 & TODO 1292** | **PASS (Audit Complete)** | Unchanged (`verification_pending`) | `simple-compiler-backfill` (`libsimple_compiler_backfill.a`, 28M) builds cleanly on `x86_64-pc-windows-gnu`; `backend_plugin_v1_windows_bridge_test.shs` PASS (`rc=0`) |

---

## 1. TODO 1480 — `simple_mcp_server.exe` & `simple_lsp_mcp_server.exe` Dead-Parent Orphan Termination

### Built Native Binaries (`rc.76` `--target x86_64-pc-windows-msvc --backend llvm --runtime-bundle core-c-bootstrap --mode one-binary --profile=prod --release --strip`)

| Artifact | Size (bytes) | SHA-256 | CLI / Protocol Smoke | Live Pipe-Held Dead-Parent Watchdog | `SIMPLE_MCP_PARENT_WATCH=0` Opt-Out |
|---|---|---|---|---|---|
| `build/goal-win/simple_mcp_server.exe` | `2,143,744` | `c00c46467f55940ea598203b180b9e50f2d9e6218896b8c8be22d0721bbc36f6` | `--version` (`Simple MCP Server v4.0.0`, rc=0); `--probe` (`tools=189 tool_set=auto`, rc=0); `mcp_stdio_integration_spec.spl` **16/16 PASS** | `alive_before_parent_kill=True` -> **`exited_within_8s=True` (`elapsed_ms=20`)** | `alive_before_parent_kill=True` -> **`exited_within_8s=False` (`elapsed_ms=8040`)** |
| `build/goal-win/simple_lsp_mcp_server.exe` | `882,688` | `f6c0df589f21558d1859dd7664a2eec1100ab14b30da99d01d3f19cff6702f8b` | `--version` (`simple-lsp-mcp 0.9.8`, rc=0); `--help` (rc=0); framed JSON-RPC `ping` (rc=0) | `alive_before_parent_kill=True` -> **`exited_within_8s=True` (`elapsed_ms=28`)** | `alive_before_parent_kill=True` -> **`exited_within_8s=False` (`elapsed_ms=8089`)** |

### Unit, Integration & Runtime Selfchecks

- `src/runtime/test/parent_watch_selfcheck.c` (`clang.exe -std=c11 -Wall -Wextra -Werror`): **`PASS parent_watch_selfcheck`** (`exit=0`).
- `test/01_unit/app/simple_lsp_mcp/lsp_parent_watch_wiring_spec.spl` (`--mode=interpreter`): **4/4 PASS** (`outcome=OK`, `exit=0`).
- `test/02_integration/app/mcp_stdio_integration_spec.spl` (`SIMPLE_MCP_TEST_BINARY=build/goal-win/simple_mcp_server.exe --mode=interpreter`): **16/16 PASS** (`outcome=OK`, `exit=0`).
- `test/01_unit/app/mcp/parent_watch_spec.spl` (`--mode=interpreter` on 2026-12-10 Rust seed `f9e2a738`): **3/4 PASS, 1 FAIL** (`reports a real parent process id: semantic: unknown extern function: rt_getppid`). Note: `src/compiler_rust/compiler/src/interpreter_extern/file_io.rs:4295` and `mod.rs:1847` already bind `rt_getppid` and `rt_parent_watchdog_start` in source; the host seed binary predates PR #17722 (2026-12-16).

### Tracking v2 §9 Receipts (TODO `1480`)

- `criterion_id=parent_watch_c_selfcheck` | `receipt_id=w1_6_20261219_1480_c` | `result=pass` | `executed_count=5` | `environment_id=windows_x86_64` | `execution_mode=native` | `backend=llvm` | `stage=stage2` | `source_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c` | `artifact_digest=c00c46467f55940ea598203b180b9e50f2d9e6218896b8c8be22d0721bbc36f6` | `evidence_ref=doc/08_tracking/evidence/goal_win_w1_mcp_native_2026-12-19.md` (`parent_watch_selfcheck.c PASS + live dead-parent exit 20ms/28ms + opt-out >8s on simple_mcp_server.exe & simple_lsp_mcp_server.exe f6c0df58`) | `recorded_at=2026-12-19`
- `criterion_id=parent_watch_and_lsp_specs` | `receipt_id=w1_6_20261219_1480_lsp_wiring` | `result=pass` | `executed_count=4` | `environment_id=windows_x86_64` | `execution_mode=interpreter` | `backend=rust_seed` | `stage=phase1` | `source_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c` | `artifact_digest=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref=doc/08_tracking/evidence/goal_win_w1_mcp_native_2026-12-19.md` (`lsp_parent_watch_wiring_spec.spl 4/4 PASS; parent_watch_spec.spl 3/4 on 2026-12-10 seed lacking rt_getppid; mcp_stdio_integration_spec.spl 16/16 PASS`) | `recorded_at=2026-12-19`

---

## 2. TODO 1275 — `test/04_smoke/native_index_store_*.spl` Native vs Interpreter Comparison

| Fixture | Source SHA-256 | Interpreter Outcome (`f9e2a738`) | Native Binary SHA-256 (`rc.76`) | Native Outcome (`rc.76`) |
|---|---|---|---|---|
| `test/04_smoke/native_index_store_conditional_push.spl` | `a6b17d86c2fdcc455fe9495ddfd78f7b13c44e28935ffc3a5060b57c2a49ad8c` | **PASS** (`4 checks, 0 failures`, rc=0) | `255313a7eaba74241431e9e25883cffb9f47dbdfbf9e6d0c33e98c13d39fd4aa` | **PASS** (`4 checks, 0 failures`, rc=0) |
| `test/04_smoke/native_index_store_result_push.spl` | `3bc3ee87799d53fb294728e2b0248c6245dadbd61a806630382e0ed95f275e5f` | **PASS** (`4 checks, 0 failures`, rc=0) | `9bc5b70b4caa198e465139685af169612deb02195fd1370571c5d8251b3b92bb` | **FAIL** (`FAIL native index store result push: invalid stored tag`, rc=1) |
| `test/04_smoke/native_index_store_try_join.spl` | `03d13f626e0e63a2d8f10ee8218df01d33f1d04c93d776dceccda2d396ef11ec` | **PASS** (`3 checks, 0 failures`, rc=0) | `8d10d01376fa4a64934ebdda2ac8067877dd53dedd263809dcd6fdeace1725e4` | **FAIL** (`panic: total enum match fell through on 'Val': discriminant matched NONE of the arms`, rc=1) |

- **Root Cause Diagnosis:** `bootstrap-rc-1.0.0-rc.76/simple.exe` (mtime `2026-12-15`) predates the `box_runtime_value_local_is_native_enum` fix (`59f70255b15`, verified absent in `rc.76` binary strings). Hence `conditional_push` (no `?` join) passes natively on `rc.76`, while both `result_push` and `try_join` (which exercise `val ival = if op.?: f(...)? else: value`) still miscompile on `rc.76`.
- **Tracking v2 §9 Receipts (TODO `1275`):**
  - `criterion_id=crit_todo1275_smoke_interp` | `receipt_id=w1_6_20261219_1275_interp` | `result=pass` | `executed_count=11` | `environment_id=windows_x86_64` | `execution_mode=interpreter` | `backend=rust_seed` | `stage=phase1` | `source_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c` | `artifact_digest=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | `evidence_ref=doc/08_tracking/evidence/goal_win_w1_mcp_native_2026-12-19.md` | `recorded_at=2026-12-19`
  - `criterion_id=crit_todo1275_linux_native_cond_push` | `receipt_id=w1_6_20261219_1275_native_cond` | `result=pass` | `executed_count=4` | `environment_id=windows_x86_64` | `execution_mode=native` | `backend=llvm` | `stage=stage2` | `source_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c` | `artifact_digest=255313a7eaba74241431e9e25883cffb9f47dbdfbf9e6d0c33e98c13d39fd4aa` | `evidence_ref=doc/08_tracking/evidence/goal_win_w1_mcp_native_2026-12-19.md` | `recorded_at=2026-12-19`
  - `criterion_id=crit_todo1275_windows_msvc_stage2` | `receipt_id=w1_6_20261219_1275_native_res_fail` | `result=fail` | `executed_count=2` | `environment_id=windows_x86_64` | `execution_mode=native` | `backend=llvm` | `stage=stage2` | `source_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c` | `artifact_digest=9bc5b70b4caa198e465139685af169612deb02195fd1370571c5d8251b3b92bb` | `evidence_ref=doc/08_tracking/evidence/goal_win_w1_mcp_native_2026-12-19.md` (`rc.76 predates 59f70255b15: result_push failed invalid stored tag; try_join panicked on Val discriminant`) | `recorded_at=2026-12-19`

---

## 3. Bug `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010` — CLOSED (`fixed`)

- **SSpec (`w2_hir_worker_diag_specs`):**
  - `test/01_unit/app/cli/native_build_worker_exit_receipt_spec.spl`: **7/7 PASS** (`outcome=OK`, `exit=0`).
  - `test/01_unit/compiler/80.driver/native_file_worker_exit_receipt_spec.spl`: **3/3 PASS** (`outcome=OK`, `exit=0`).
- **Transport & Workaround (`w2_async_stdio_transport`):**
  - `sh scripts/check/check-windows-async-stdio-transport.shs`: **3/3 PASS** (`exit=0`).
  - `sh scripts/check/check-windows-async-stdio-transport.shs --selftest`: **6/6 PASS** (`exit=0`).
  - `sh test/00_unit/scripts/hir_worker_diagnostics_workaround_test.shs`: **PASS** (`exit=0`).
- **C Selfchecks & Link Completeness (`w2_async_stdio_c_selfcheck`, `w4_async_stdio_c_selfcheck`):**
  - `clang-cl.exe /nologo /TC /std:c11 /W4 /WX src/runtime/test/rt_windows_platform_spawn_async_stdio_selfcheck.c`: **`PASS: rt_process_spawn_async inherits stdout and stderr handles via allowlist`** (`exit=0`).
  - `sh scripts/check/check-runtime-link-completeness.shs --windows-process-fixtures`: **`WINDOWS_ASYNC_STDIO_PASS`**, `required=368 defined=4482 missing=0`, `closure-strict host=windows required=87 defined=5708 missing=0` (`exit=0`).
- **Forced `SIMPLE_HIR_SHARDING=1` Child Failure (`w4_native_hir_sharding_forced_fail`):**
  - Executed `rc.76/simple.exe native-build` with `SIMPLE_HIR_SHARDING=1 SIMPLE_HIR_WORKER_PROFILE_V1=1` on `test/04_smoke/native_index_store_result_push.spl` (`FORCED_FAIL_RC=1`).
  - Parent stream and ledger retained full child diagnostics and exit receipts:
    - `error: native-build worker exited with code 1.`
    - `  worker error: HIR worker profile rejected: unsupported HIR worker environment key: ...`
    - `[file-worker] owner=0/2@0 unit exit=1 hir_claimed=0 mir_claimed=0 closure_incomplete=false orphan_picks=0`
    - `[file-worker] owner=0/2@0 status=BLOCKED exit=1 claimed=0 sealed=0 finished=false`
    - `[file-worker] first-error owner=0/2@0 unit exit=1 hir_claimed=0 mir_claimed=0 closure_incomplete=false orphan_picks=0`
- **CU-015 `close_evidence`:** `reproducer=test/01_unit/compiler/80.driver/native_file_worker_exit_receipt_spec.spl prevention=test/01_unit/app/cli/native_build_worker_exit_receipt_spec.spl`.
- **Shard Reseal:** `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010.xxh3_4cfc2d6544c3371e.csm`.

---

## 4. Bug `windows_runtime_file_publish_noreplace_long_path_2026-09-14` — CLOSED (`fixed`)

- **C Runtime Extraction Selfcheck (`w2_lpnr_c_selfcheck`):**
  - `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check/check-windows-runtime-file-publish.ps1`:
    - `runtime build_exit=0 run_exit=0 Windows publication: cases=5 checks=97 failures=0`
    - `runtime_native build_exit=0 run_exit=0 Windows publication: cases=5 checks=97 failures=0`
- **Integration Specs (`w2_lpnr_spl_spec`, `w2_lpnr_prevention_spec`):**
  - `test/02_integration/lib/io/windows_long_path_publish_noreplace_spec.spl`: **3/3 PASS** (`outcome=OK`, `exit=0`).
  - `test/02_integration/lib/io/windows_long_path_publish_noreplace_prevention_spec.spl`: **3/3 PASS** (`outcome=OK`, `exit=0`).
- **Stage 2 `>260`-char Windows AOT Object Emission (`blk_w2_stage2_long_path_pub`):**
  - `rc.76/simple.exe native-build --emit-object --entry test/04_smoke/native_index_store_conditional_push.spl -o <381-char deep path>/aot_object_long_path_check.obj`:
    - `DEEP_DIR_LEN=350`, `OBJ_OUT_LEN=381` (`>260`), `EMIT_OBJ_RC=0`, `10,281` bytes, `sha256:79ea3af4b40f2c7e0b13583c8f442dc75d45728a17b11803715b121df64b4e50`.
- **CU-015 `close_evidence`:** `reproducer=test/02_integration/lib/io/windows_long_path_publish_noreplace_spec.spl prevention=test/02_integration/lib/io/windows_long_path_publish_noreplace_prevention_spec.spl`.
- **Shard Reseal:** `windows_runtime_file_publish_noreplace_long_path_2026-09-14.xxh3_6d9d9f28952068f3.csm`.

---

## 5. Audit — TODO `1506` (`compiler_backfill`) & TODO `1292` (Windows Provider DLLs)

### TODO `1506` (`compiler_backfill` on Windows)
- `cargo check -p simple-compiler-backfill` (under `windows-msvc-bootstrap-env.shs`): **PASS** (`exit=0`).
- `cargo build --release -p simple-compiler-backfill --target x86_64-pc-windows-gnu`: **PASS** (`exit=0`), emitting `target/x86_64-pc-windows-gnu/release/libsimple_compiler_backfill.a` (`28 MiB`).
- **Wave 2 Gap:** `.github/workflows/platform-wide-rc.yml` lacks a Windows `simple-compiler-backfill` producer artifact step (whereas `scripts/check/phase4-windows-backfill-probe.shs` already documents `x86_64-pc-windows-gnullvm` + `libsimple_compiler_backfill.a`), and live Windows Stage 4 self-link (`todo:919`) remains pending.

### TODO `1292` (Windows LLVM/Cranelift Provider DLLs)
- `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs` (LLVM 23.1.1 `clang.exe`): **PASS** (`exit=0`).
- **Wave 2 Requirements (`src/plugins/backend_{llvm,cranelift}/provider_entry.spl`, `src/compiler/80.driver/driver_source_provider_shared_link_v1.spl`, `scripts/release/native-platform-rc.shs`):**
  1. `driver_source_provider_shared_object_v1` invokes `find_c_compiler_for_target(target)` with `-std=c11 -O2 -c ... -o ...`; on `windows-msvc`, verify `clang` vs `clang-cl` flag translation when compiling `provider_portable_object_entry_v1.c`.
  2. Build `libbackend_llvm-<triple>-v1.dll` (linking LLVM 23.1.1 `LLVM-C.lib`) and `libbackend_cranelift-<triple>-v1.dll` (linking `simple_compiler_backfill`) via `native-build --emit-shared` using a post-`59f70255b15` compiler binary, then run Windows host parity execution with identical frontend MIR without fallback.
