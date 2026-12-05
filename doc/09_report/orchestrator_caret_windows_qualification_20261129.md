# Orchestrator & Caret Suite Windows x64 Qualification Report (2026-11-29)

## Qualification Scope & Provenance

This report records the `release/1.0.0` Windows x64 qualification run for Simple Orchestrator and Caret Suite executed on **2026-11-29**.

> **IMPORTANT PROVENANCE NOTICE:** All spec runs and loopback diagnostics below were executed under the **Rust bootstrap seed interpreter** (`--mode=interpreter`), **NOT** a self-hosted native Windows binary (`bin/release/x86_64-pc-windows-msvc/simple.exe` does not exist on this candidate). Accordingly, **self-hosted native qualification is NOT claimed**; native compilation, LLVM native test execution, and native closure remain **BLOCKED** / **FAIL**.

| Field | Observed Value |
| --- | --- |
| **Target Branch** | `release/1.0.0` |
| **Host OS** | `Microsoft Windows NT 10.0.26300.0` |
| **CPU Architecture** | `X64` |
| **Docker ServerVersion** | `29.10.1` |
| **Windows Container Image** | `mcr.microsoft.com/windows/nanoserver:ltsc2025` |
| **Image Id** | `sha256:b911cb54b918608b1fe776b4627c57875e1cb74d6746703ac6155530d23e4587` |
| **Image RepoDigests** | `["mcr.microsoft.com/windows/nanoserver@sha256:5c42e42b31816a3a7619cb71b4f14353793a47293e198dbde8fe4fce2c8935cb"]` |
| **Image OsVersion** | `10.0.26100.33828` |
| **Runner Binary (Rust Bootstrap Seed)** | `C:\dev\keep\seeds\simple-local-20261129a.exe` (`--mode=interpreter`) |
| **Runner SHA256** | `E0239005D3BD136F42876FCE568E3A88FFAF2166082800FE1D31C969668D9D34` |
| **`.seed-rev`** | `7fc1937ebc4556b16609b90daeeaa049bd575060` |
| **Runner `--version` build-commit** | `9400391e7fd47a8415b25cdbc30b252a9e96cb82` |
| **PR #1 (Windows Unit/Gateway Fixes)** | [PR #12668](https://github.com/ormastes/simple/pull/12668) merged into `release/1.0.0` at `e7361c235680de90b493fc1d12d5302d3e62c021` (rebased onto `release/1.0.0` after [PR #12604](https://github.com/ormastes/simple/pull/12604) landed `src/app/llm_caret/cs_orchestrator_v1.spl`; initial [PR #12659](https://github.com/ormastes/simple/pull/12659) closed unmerged due to that upstream conflict) |

---

## Per-Spec & Probe Execution Summary

### Batch 2A — Windows Docker & Host Disposition Specs

| Spec | Status | Passed / Total | Failed | Blocked | Exit Code | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `test/03_system/app/orchestrator/feature/windows_docker_live_process_spec.spl` | **PASS** | 1 / 1 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_docker_primary_terminal_v4_spec.spl` | **PASS** | 7 / 7 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_host_cleanup_disposition_v1_spec.spl` | **PASS** | 3 / 3 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_docker_control_deadline_v1_spec.spl` | **PASS** | 4 / 4 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_docker_process_contract_spec.spl` | **PASS** | 24 / 24 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_docker_process_runtime_spec.spl` | **PASS** | 30 / 30 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_managed_host_claim_v1_spec.spl` | **FAIL** | 0 / 2 | 2 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |

### Batch 2B — Windows Simple Container & Native Host Specs

| Spec | Status | Passed / Total | Failed | Blocked | Exit Code | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `test/03_system/app/orchestrator/feature/windows_simple_container_adapter_recovery_v2_spec.spl` | **PASS** | 4 / 4 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_simple_container_api_spec.spl` | **PASS** | 5 / 5 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/windows_host_migration_genesis_guard_v1_spec.spl` | **FAIL** | 0 / 1 | 1 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |
| `test/03_system/app/orchestrator/feature/windows_host_retained_projection_v3_spec.spl` | **FAIL** | 0 / 2 | 2 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |
| `test/03_system/app/orchestrator/feature/windows_journal_store_native_v1_spec.spl` | **FAIL** | 0 / 8 | 8 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |
| `test/03_system/app/orchestrator/feature/windows_execution_origin_v4_spec.spl` | **FAIL** | 0 / 4 | 4 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |
| `test/03_system/app/orchestrator/feature/windows_managed_stream_cleanup_v2_spec.spl` | **FAIL** | 0 / 2 | 2 | 0 | 1 | `rt_windows_private_alloc_v1` absent in Rust seed + `C:\` ACL |
| `test/03_system/app/orchestrator/feature/windows_primary_geometry_native_v2_spec.spl` | **FAIL** | 0 / 1 | 1 | 0 | 1 | `rt_windows_private_alloc_v1` / `rt_windows_pty_owner_thread_guard_v1` seed gap + `C:\` ACL |

### Batch 2C — Caret, SSH, Host Identity & Acceptance Specs

| Spec | Status | Passed / Total | Failed | Blocked | Exit Code | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `test/01_unit/app/orchestrator/server_ssh_v1_spec.spl` | **PASS** | 14 / 14 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/orchestrator/caret_session_protocol_v1_spec.spl` | **PASS** | 2 / 2 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/orchestrator/host_identity_v1_spec.spl` | **PASS** | 27 / 27 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/llm_caret/orchestrator_client_spec.spl` | **PASS** | 10 / 10 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/llm_caret/orchestrator_execution_client_spec.spl` | **PASS** | 7 / 7 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/orchestrator/host_identity_store_secret_wipe_v1_spec.spl` | **PASS** | 3 / 3 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/orchestrator/host_identity_store_windows_v1_parse_spec.spl` | **PASS** | 1 / 1 | 0 | 0 | 0 | Seed interpreter |
| `test/01_unit/app/orchestrator/windows_host_identity_v1_spec.spl` | **PASS** | 5 / 5 | 0 | 0 | 0 | Seed interpreter |
| `test/03_system/app/orchestrator/feature/caret_desktop_ssh_gateway_spec.spl` | **BLOCKED** | 0 / 1 | 0 | 1 | 6 | Missing `sshd.exe` / WSL / SSH acceptance fixture |
| `test/03_system/app/orchestrator/feature/caret_controller_cli_acceptance_spec.spl` | **BLOCKED** | 0 / 6 | 0 | 6 | 6 | Missing `sshd.exe` / WSL / acceptance fixture |
| `test/03_system/app/orchestrator/feature/caret_orchestrator_container_agy_acceptance_spec.spl` | **BLOCKED** | 0 / 2 | 0 | 2 | 6 | Missing `sshd.exe` / WSL / acceptance fixture |

### Fixes, Loopback & Native Closure Probes

| Check / Spec | Status | Result / Counts | Exit Code | Notes |
| --- | --- | --- | --- | --- |
| `test/01_unit/app/orchestrator/controller_gateway_v1_spec.spl` | **PASS** | 35 / 35 (up from baseline 26 / 35) | 0 | Landed in [PR #12668](https://github.com/ormastes/simple/pull/12668) |
| `test/01_unit/app/llm_caret/cs_orchestrator_windows_v1_spec.spl` | **PASS** | 4 / 4 | 0 | Landed in [PR #12668](https://github.com/ormastes/simple/pull/12668) |
| `test/03_system/app/orchestrator/feature/server_contexts_spec.spl` | **FAIL** | Baseline: 3 / 4, 1 failed; Re-run with `TMPDIR`/`TEMP`/`TMP` facade: 3 / 4, 1 failed | 1 | Reverted spec edit before PR #1. Example 4 (`retains submission and cancellation through the typed controller gateway`) failed with `semantic: test/03_system/app/orchestrator/feature/server_contexts_spec.spl:422:31: called unwrap on Err: path-invalid` |
| `test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` | **BLOCKED** | executed=1, blocked=1 (unconfigured) | 6 | Native loopback env/binary fixture unconfigured |
| `scripts/check/check-llm-caret-native-closure.shs --check` | **BLOCKED** | `closure_status=BLOCKED`, `blocked_reason=simple_core_archive_not_supplied` | 6 | Core archive not supplied |
| `C:\dev\keep\seeds\simple-local-20261129a.exe native-build --help` | **FAIL** | HIR lowering `error[E1003]` in `src/app/cli/native_build_main.spl` | nonzero | Prevents Windows native-build invocation |

---

## Live Windows `caret-serve` + `caret-client` Seed-Interpreter Loopback Diagnostic

An end-to-end loopback diagnostic was executed directly on Windows x64 using the Rust bootstrap seed interpreter (`C:\dev\keep\seeds\simple-local-20261129a.exe` running `src/app/orchestrator/main.spl`):

| Metric / Observation | Observed Value |
| --- | --- |
| **Listen Address** | `127.0.0.1:58276` |
| **Server Readiness Time (`READY_SEC`)** | `449.75s` |
| **`caret-client status` (`STATUS_EXIT`)** | `0` (`349.23s`) |
| **`caret-client shutdown` (`SHUTDOWN_EXIT`)** | `0` (`331.99s`) |
| **Total Server Duration (`TOTAL_SERVE_SEC`)** | `1131.11s` |
| **Server SDN Present After Shutdown (`SERVER_SDN_EXISTS_AFTER`)** | `False` |
| **Post-Shutdown `caret-client status` (`AFTER_STATUS_EXIT`)** | `1` (`373.34s`, `orchestrator-caret-server-not-running`) |
| **`src/app/orchestrator/main.spl --help` Cold Timing** | `599.76s` |

This diagnostic confirms the Caret loopback protocol, status query, clean shutdown, state-file removal, and post-shutdown refusal work under the seed interpreter on Windows, while also highlighting severe interpreter cold-start latency (~330–600s per invocation) that makes self-hosted native compilation mandatory before production qualification.

---

## Root Causes for All `FAIL` / `BLOCKED` / `NOT_RUN` Items

1. **Missing Core Archive for Native Closure (`simple_core_archive_not_supplied`)**: `scripts/check/check-llm-caret-native-closure.shs --check` exits `6` with `closure_status=BLOCKED` (`blocked_reason=simple_core_archive_not_supplied`).
2. **`native-build` HIR Lowering Failure (`error[E1003]`)**: `native-build --help` fails during HIR lowering (`error[E1003]`) in `src/app/cli/native_build_main.spl`.
3. **No Self-Hosted Windows Native Binary**: No `bin/release/x86_64-pc-windows-msvc/simple.exe` binary exists. All executed specs ran under the Rust bootstrap seed (`simple-local-20261129a.exe --mode=interpreter`), so native qualification (`--mode=native --native-backend=llvm`) cannot run.
4. **Missing Windows OpenSSH Server (`sshd.exe`) / WSL & Unconfigured Acceptance Fixtures**: `caret_desktop_ssh_gateway_spec.spl`, `caret_controller_cli_acceptance_spec.spl`, and `caret_orchestrator_container_agy_acceptance_spec.spl` exit `6` (`BLOCKED`) due to missing `sshd.exe`/WSL and unconfigured SSH acceptance environment/fixtures; `caret_native_loopback_spec.spl` exits `6` (`BLOCKED`, unconfigured).
5. **Missing `rt_windows_private_alloc_v1` in Rust Seed + Non-Elevated `C:\` ACL Rejection**:
   - The Rust bootstrap seed lacks extern `rt_windows_private_alloc_v1`.
   - On non-elevated Windows hosts, `C:\` carries `NT AUTHORITY\Authenticated Users:(AD)` ACL entries, which `wp_security_v1` rejects for private root provisioning.
   - Together, these cause failures in `windows_managed_host_claim_v1_spec.spl` (0/2), `windows_host_migration_genesis_guard_v1_spec.spl` (0/1), `windows_host_retained_projection_v3_spec.spl` (0/2), `windows_journal_store_native_v1_spec.spl` (0/8), `windows_execution_origin_v4_spec.spl` (0/4), `windows_managed_stream_cleanup_v2_spec.spl` (0/2), `windows_primary_geometry_native_v2_spec.spl` (0/1), and `server_contexts_spec.spl` example 4 (`called unwrap on Err: path-invalid` at `server_contexts_spec.spl:422:31` even when `TMPDIR`/`TEMP`/`TMP` is supplied instead of `/tmp`).
6. **Stubbed `rt_windows_pty_owner_thread_guard_v1` in Rust Runtime**: `src/compiler_rust/runtime/src/value/sffi/process_environment_v1.rs:221` contains a stub returning `0`.
7. **Other Platform Matrix Rows (`macOS arm64` and `Linux ARM64`)**: Executed on a Windows x64 host only; macOS `arm64` loopback/SSH/provider rows and Linux `ARM64` cross-host SSH rows are **NOT_RUN** in this report.

---

## Update — Windows Gateway, Native-Build & Stage-3 Native Orchestrator Probe (2026-11-29)

Follow-up fixes and native qualification probes on `release/1.0.0` resolved the Windows synthetic gateway path defect and the CLI `native-build` `SPL-PAT-001` crash, and isolated the exact Stage-3 native compilation blocker on this loaded host:

### 1. Windows Controller Gateway & `server_contexts_spec.spl` Fix ([PR #12748](https://github.com/ormastes/simple/pull/12748))

- **Merge SHA:** `5c9d2c39bcb16883ea0053a2aed9e594826171b8`
- **Root Cause & Fix:** `controller_gateway_response_v1` in `src/app/orchestrator/controller_gateway_v1.spl` constructed decode-only synthetic placeholder paths (`"/transport-decoder"`, `"/transport-state"`, `"/transport-source"`, `"/transport-packet"`) that failed `host_path_is_absolute` on Windows with `Err("path-invalid")`. Added `gateway_synthetic_path_v1(leaf: text) -> text` (using `"C:/" + leaf` when `"/" + leaf` is not absolute on the host). Also added `server_test_parent_dir_v1()` (`TMPDIR` -> `TEMP` -> `TMP` -> `"/tmp"`) in `test/03_system/app/orchestrator/feature/server_contexts_spec.spl`.
- **Verified Results (`simple-local-20261129a.exe --mode=interpreter`):**
  - `test/01_unit/app/orchestrator/controller_gateway_v1_spec.spl`: **36 / 36 PASS** (up from 35 / 35), exit `0`.
  - `test/03_system/app/orchestrator/feature/server_contexts_spec.spl`: **4 / 4 PASS** (up from 3 / 4 FAIL), exit `0`.
  - Updated `doc/06_spec/03_system/app/orchestrator/feature/server_contexts_spec.md` header to record seed-interpreter `4/4 PASS` (not self-hosted native qualification).

### 2. CLI `native-build` Shard Admission `SPL-PAT-001` Fix ([PR #12750](https://github.com/ormastes/simple/pull/12750))

- **Merge SHA:** `27e45adc6c5de1c1ce6f3211105539f3664ab2e6`
- **Root Cause & Fix:** `native_build_small_closure_max_v1` in `src/app/cli/native_build_shard_admission.spl` matched `configured.parse_int()` against `Some(value)` / `None`, triggering `error[SPL-PAT-001]: pattern Some(_) expects Option<T>, found i64`. Replaced the match with an overflow-checked ASCII decimal accumulator (guarding `i64` max `9223372036854775807`), plus boundary assertions in `test/01_unit/app/cli/focused_hir_closure_admission_spec.spl`.
- **Verified Results (`simple-local-20261129a.exe`):**
  - `native-build --help`: **exit `0`** (zero `SPL-PAT-001` / `E1003` errors).
  - `test/01_unit/app/cli/focused_hir_closure_admission_spec.spl --mode=interpreter`: **6 / 6 PASS** (exit `0`).
  - `test/01_unit/app/cli/shard_zero_workers_in_process_spec.spl --mode=interpreter`: **6 / 6 PASS** (exit `0`).
  - `test/03_system/app/compiler/feature/first_object_latency_stage2_spec.spl --mode=interpreter`: **8 / 8 PASS** (exit `0`).
  - `test/01_unit/app/cli/native_build_digit_accumulator_class_spec.spl`: `run` with `SIMPLE_JIT_SPEC_ENTRY=1` **7 / 7 PASS** (exit `0`); pure `--mode=interpreter` timed out at `930000ms` loading `native_build_main`.

### 3. Stage-3 Native Windows Orchestrator Build Probe (`BLOCKED` at SCV Admission)

- **Producer:** `simple-stage3-p3to3-1.0.0-rc.68-windows-x86_64-msvc.exe` (SHA256 `35CA37211F484D4CC687E0F0242DACED83627ADD92D88A89FFEFDCB66CB7C26F`, `--version`: `simple-bootstrap 1.0.0-rc.1`, exit `0`) paired with `llvm-mingw-20260922-ucrt-x86_64` (`clang.exe --target=x86_64-w64-windows-gnu`).
- **Command:** `native-build --source src/app --source src/lib --source src/app/orchestrator --entry-closure --entry src/app/orchestrator/main.spl --target x86_64-pc-windows-gnu --backend=llvm --mode one-binary --runtime-bundle core-c-bootstrap --threads 1` against clean worktree `08a13f265a5`.
- **Result:** `BUILD_EXIT_CODE=1` (`165516ms`), no binary emitted (`SCV-E-ADMISSION: git-event-refresh-failed`).
- **Root Cause:** `src/app/compiler_entrypoint/inventory_events.spl:168` sets `compiler_inventory_git_bound_ms_v1() -> 120000` (enforced `<= 120000` by `test/01_unit/app/compiler_entrypoint/inventory_git_walk_budget_spec.spl`). On cold SCV init under active background CPU contention on this host, `git ls-files -t --cached --others --modified --exclude-standard` over ~103k files measured `134,521ms`–`144,443ms` (`> 120000ms`), whereas warm `git status --porcelain=v1` measured `27,091ms`.
- **Downstream Impact:** `test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` remains **BLOCKED** (`executed=1, blocked=1`, exit `6`), and native compilation of Windows managed-host specs (`windows_managed_host_claim_v1_spec.spl`, `windows_journal_store_native_v1_spec.spl`) remains unexecuted on this host (static inspection confirmed `src/runtime/runtime_native.c` includes both `runtime_windows_pty_owner_thread_private.h` and `runtime_windows_private_root.h`, unlike the Rust seed runtime).
