# Windows TODO T4 Verification Evidence: MCP Parent Watch, Stage-4 Backfill & Spec Runner (2026-12-18)

**Lane:** Win TODO T4 MCP & Stage4  
**Host:** Windows x86_64 (`windows_x86_64`)  
**Base commit (`origin/release/1.0.0`):** `d0816f32fa730b03851892c56c85e3d73c30720b`  
**Assigned TODOs:** `1480`, `1506`, `1505`

---

## 1. Host Binaries & Toolchain Provenance

| Artifact / Tool | Path | Mtime (UTC) | Size (bytes) | SHA-256 |
|---|---|---|---|---|
| `bin/simple.exe` (`Simple Language v1.0.0-rc.1`, commit `1343b77b`) | `C:\dev\simple\bin\simple.exe` | `2026-12-05T00:42:42Z` | `38403072` | `a2e9dd36d0e0f6c2e452fe645c52da140c3f0ee0725ab19227cf80a027bca39a` |
| `target/bootstrap/simple.exe` (`Simple Language v1.0.0-rc.1`, commit `3643a5c5`) | `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` | `2026-12-10T02:04:44Z` | — | `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` |
| `bootstrap-rc-1.0.0-rc.76/simple.exe` (`Simple Bootstrap Compiler v1.0.0-rc.1`) | `C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe` | — | — | `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234` |
| `simple_mcp_server.exe` | `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple_mcp_server.exe` | `2026-12-15T05:44:09Z` | `2102272` | `61726095ce75cfd40b2039d95b8c397a818507f105d51ba1678cd89d54dff10f` |
| `simple_lsp_mcp_server.exe` | `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple_lsp_mcp_server.exe` | `2026-12-15T05:44:09Z` | `904704` | `3e45a33b40e9dd1862eeedbc249114cf021c6958ec210dd02cc2c2fd3990d9db` |
| `simple_test_runner.exe` (`Simple Test Runner v0.8.1`) | `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple_test_runner.exe` | `2026-12-15T05:44:09Z` | `1504768` | `f8caf2d82b54578fa9a85f0d2ca4c436b14469d7c662a841d587ec4bd733bcdf` |
| Clang / LLVM | `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin\clang.exe` | — | — | — |

Note: `bin/release/x86_64-pc-windows-msvc/simple.exe` is absent in the checkout.

---

## 2. TODO 1480 — `2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows`

**Closable:** `NO` (`NOT_CLOSABLE_YET`)

### Checks Executed

1. **C Runtime Selfcheck (`crit_c_selfcheck`):**
   - Command: `clang.exe -o %TEMP%\parent_watch_selfcheck_t4.exe src\runtime\test\parent_watch_selfcheck.c && %TEMP%\parent_watch_selfcheck_t4.exe`
   - Result: **PASS** (`[simple-runtime] parent process exited, exiting` / `PASS parent_watch_selfcheck`, `exit=0`).
   - Verified `src/runtime/platform/runtime_parent_watch.h` (`WaitForSingleObject` on parent handle with creation-time PID-reuse check) and `src/app/mcp/parent_watch.spl` / `src/app/mcp/main.spl:666` arming `mcp_parent_watch_install`.

2. **SSpec (`crit_parent_watch_spec` — `test/01_unit/app/mcp/parent_watch_spec.spl`):**
   - On `bin/simple.exe` (`a2e9dd36...`, 2026-12-05): `outcome=ERROR`, `exit=1` (`semantic: src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator '@representation_boundary' on function 'cli_arg_count'`).
   - On `target/bootstrap/simple.exe` (`f9e2a738...`, 2026-12-10): `4 examples, 1 failure`, `outcome=ERROR`, `exit=1`:
     - `is enabled unless SIMPLE_MCP_PARENT_WATCH is exactly 0` — PASS
     - `maps watchdog start status to the serve-loop action` — PASS
     - `does nothing when disabled` — PASS
     - `reports a real parent process id` — **FAIL** (`semantic: unknown extern function: rt_getppid`).
   - Same `3 passed, 1 failed` (`unknown extern function: rt_getppid`) via `simple_test_runner.exe` with `SIMPLE_BINARY=...target\bootstrap\simple.exe`.

3. **Live Windows Dead-Parent Test:**
   - Spawned a PowerShell parent with redirected stdin (kept open by the test harness to simulate an inherited pipe write handle where stdin EOF does not arrive on parent death), which launched each MCP server binary, waited 1 s, verified child alive, forcibly terminated the parent (`Stop-Process -Force`), and polled up to 15 s (always killing child PID in `finally`):
     - `simple_mcp_server.exe` (`61726095...`): `parent_pid=12472`, `child_pid=23428`, `alive_before_kill=True`, **`self_exited_within_15s=False`**, `elapsed_ms=15097`.
     - `simple_lsp_mcp_server.exe` (`3e45a33b...`): `parent_pid=9412`, `child_pid=4412`, `alive_before_kill=True`, **`self_exited_within_15s=False`**, `elapsed_ms=15159`.
   - **Root-cause diagnosis:**
     - Both deployed binaries were built `2026-12-15T05:44:09Z`, predating commit `2c23e1e7a09` (`2026-12-16`, PR #17722) that added `rt_getppid` and `rt_parent_watchdog_start`. ASCII inspection of `simple_mcp_server.exe` confirms `has_rt_parent_watchdog_start=False` and `has_SIMPLE_MCP_PARENT_WATCH=False`.
     - Additionally, `src/app/simple_lsp_mcp/*.spl` does not yet invoke `mcp_parent_watch_install` (only `src/app/mcp/main.spl` does).
   - **Blocker:** `blk_win_rebuilt_mcp_binary` — requires rebuilding and redeploying Windows native `simple_mcp_server.exe` and a Windows runtime/seed containing `rt_getppid` and `rt_parent_watchdog_start`.

---

## 3. TODO 1506 — `windows_stage4_compiler_backfill_capsule_missing_2026-12-15`

**Closable:** `NO` (`NOT_CLOSABLE_NEEDS_STAGE4_LINK`)

### Checks Executed

1. **Reproducer Spec (`crit_repro` — `test/01_unit/compiler/backend/windows_stage4_compiler_backfill_reproducer_spec.spl`):**
   - Command: `PATH="C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin;$PATH" SIMPLE_LIB=...\src SIMPLE_BINARY=...\target\bootstrap\simple.exe simple.exe test test/01_unit/compiler/backend/windows_stage4_compiler_backfill_reproducer_spec.spl --mode=interpreter`
   - Result: **PASS** (`3 examples, 0 failures`, `outcome=OK declared>=3 executed=3 passed=3 failed=0`, `exit=0`).

2. **Prevention Spec (`crit_prev` — `test/01_unit/compiler/backend/windows_stage4_compiler_backfill_prevention_spec.spl`):**
   - Command: same environment as above (uses `clang`, `llvm-ar`, `llvm-nm`, `llvm-objdump` from LLVM 23.1.1).
   - Result: **PASS** (`1 total, 1 passed, 0 failed`, `outcome=OK declared>=1 executed=1 passed=1 failed=0`, `exit=0`).

3. **Producer & Live Stage-4 Link Audit:**
   - No `libsimple_compiler_backfill.a` or `simple_compiler_backfill.lib` exists under `bin/` or `src/compiler_rust/target/bootstrap/`.
   - `.github/workflows/platform-wide-rc.yml` has `cargo build ... -p simple-compiler-backfill` for Linux (`aarch64`/`x86_64`), but no Windows `simple-compiler-backfill` producer build or live Windows P4 Stage-4 self-link yet.
   - **Blocker:** `blk_win_stage4_producer_artifact` — Option B consumer contracts pass (`3/3` + `1/1`), but Windows CI Rust producer emission of manifest-only `libsimple_compiler_backfill.a` and live Windows P4 Stage-4 self-link remain unverified.

---

## 4. TODO 1505 — `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`

**Closable:** `NO` (`NOT_CLOSABLE_YET`)

### Checks Executed

1. **Source Inspection:**
   - `src/lib/nogc_sync_mut/spec.spl` (`_bdd_probe_atomic_cell`, lines 56-61) maps `atomic_int_new(0) == nil` to `0`, avoiding `nil >= 2097152`.
   - `src/lib/nogc_async_mut/io/env_ops.spl` uses `.to_lower()` across `os_value_is_windows`, `host_arch`, and `host_os`.

2. **Live Spec & Probe Execution on Windows:**
   - On `bin/simple.exe` (`a2e9dd36...`, 2026-12-05):
     - `simple.exe run test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`: `outcome=ERROR`, `exit=1` (`unknown decorator '@representation_boundary' on function 'file_read_borrowed_bytes'`).
     - `simple.exe run test/01_unit/app/mcp/ctx_parse_string_array_spec.spl`: `outcome=ERROR`, `exit=1` (`unknown decorator '@representation_boundary' on function 'env_get_nilable'`).
   - On `target/bootstrap/simple.exe` (`f9e2a738...`, 2026-12-10) with `SIMPLE_LIB=src`:
     - `simple.exe run test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`: **PASS** (`17 passed, 0 failed`, `outcome=OK`, `exit=0`).
     - `simple_test_runner.exe test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl --mode=interpreter` (with `SIMPLE_BINARY=...target\bootstrap\simple.exe`): **PASS** (`17 total, 17 passed, 0 failed`, `outcome=OK`, `exit=0`).
     - `simple.exe run test/01_unit/app/mcp/ctx_parse_string_array_spec.spl`: **PASS** (`3 examples, 0 failures`, `outcome=OK`, `exit=0`).
     - `simple.exe test test/01_unit/app/mcp/ctx_parse_string_array_spec.spl --mode=interpreter`: **PASS** (`Results: 3 total, 3 passed, 0 failed`, `exit=0`).
     - Direct script probe calling `governor_effective_max_workers(governor_create(75), 0)` via `simple.exe run`: printed `1` (`exit=0`), no `invalid operands for <`.

3. **Remaining Blocker:**
   - `blk_w3_stage4_msvc_cli` — `bin/release/x86_64-pc-windows-msvc/simple.exe` (`> rc.71`) is absent in the checkout, so Stage-4 Windows MSVC `simple.exe run/test` verification (and residual `test_db_lane_main <=` check on the Stage-4 binary) cannot be executed until a Stage-4 Windows CLI binary is built/deployed.
