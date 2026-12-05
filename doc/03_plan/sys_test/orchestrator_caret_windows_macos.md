# Windows and macOS orchestrator and Caret Suite system verification

Run each row against one pinned `release/1.0.0` candidate. Record the commit, OS build, CPU architecture, installer or build provenance, and hashes of the self-hosted `simple`, orchestrator and Caret Suite binaries. Use Windows x64 and macOS arm64 as the initial native qualification targets. Run other supported architectures as separate rows.

## System test matrix

| Client | Server | Test | Required observation |
| --- | --- | --- | --- |
| Windows x64 | Windows x64 | Native Caret loopback spec | Standalone `caret-serve` and `caret-client` complete status, shutdown and cleanup on Windows. |
| macOS arm64 | macOS arm64 | Native Caret loopback spec | Standalone `caret-serve` and `caret-client` complete status, shutdown and cleanup on macOS. |
| Windows x64 | Windows x64 | Desktop SSH spec | The real gateway returns a correlated receipt through the Windows Caret Suite transport. |
| macOS arm64 | macOS arm64 | Desktop SSH spec | The real gateway returns a correlated receipt through the macOS Caret Suite transport. |
| Windows x64 | Linux ARM64 | Desktop SSH spec | The Windows client reaches the known Linux gateway with the expected host key and controller identity. |
| macOS arm64 | Linux ARM64 | Desktop SSH spec | The macOS client reaches the known Linux gateway with the expected host key and controller identity. |
| Windows x64 | Windows x64 | Windows managed Host and Docker system specs | Signed enrollment, Windows process-isolated workload execution, primary terminal and cleanup use the native providers. |
| macOS arm64 | macOS arm64 | macOS provider and product lifecycle qualification | The declared native sandbox provider runs the local workload with bound native process identity and exact cleanup. |

The desktop SSH scenarios cover the controller inspection path for CARET-01 and CARET-02. Track the installed workload lifecycle independently. Record an unavailable native SSH gateway or backend as blocked for its row. On Windows, check the candidate’s protected SSH key-path support before provisioning the desktop SSH fixture. The [current orchestration guide](../../07_guide/tooling/orchestration_server_contexts.md) records that this projection is unavailable. Keep that refusal visible on the SSH rows and run the standalone loopback rows independently.

## Prepare each client and server

1. Build and start the candidate orchestrator gateway on the named server. Verify its native version and CLI help. Use a dedicated loopback SSH listener for same-host runs and a private test address for cross-host runs. Bind the test principal to the fixed `gateway-stdio-v1` endpoint and retain the server log.
2. Initialize a private controller store and submit the repository's [Caret agent intent fixture](../../../test/fixtures/orchestration/caret_agent_session.sdn) with the server CLI. Record its controller identity and request UID. Use the [Linux qualification runner's SSH fixture](../../../scripts/check/run-orchestrator-native-qualification.shs) as the schema reference for the gateway configuration, host-key pin, client profile and canonical `inspect` packet. On Windows, install an actual OpenSSH service fixture and a forced-command launcher suitable for the server's native shell. On macOS, run the native gateway under the dedicated SSH fixture account.
3. On the client, set this process environment. Keep identity material and private fixture paths out of retained logs.

   | Variable | Value |
   | --- | --- |
   | `SIMPLE_CARET_SSH_ACCEPTANCE_CONFIG` | Absolute path to the shared server configuration SDN |
   | `SIMPLE_CARET_SSH_ACCEPTANCE_CONTEXT` | Explicit context alias |
   | `SIMPLE_CARET_SSH_ACCEPTANCE_SERVER` | Explicit server alias |
   | `SIMPLE_CARET_SSH_ACCEPTANCE_PROFILE` | Absolute path to the private, host-key-pinned SSH profile SDN |
   | `SIMPLE_CARET_SSH_ACCEPTANCE_REQUEST` | Absolute path to the canonical read-only request SDN |

## Run the product and system tests

1. On each same-host desktop, run `simple test --mode=native --native-backend=llvm test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` with the [standalone loopback fixture](../../06_spec/03_system/app/orchestrator/feature/caret_native_loopback_spec.md). Retain the status and shutdown receipts, the supervised server’s process exit and the post-shutdown refusal.
2. Use the native CLI to run `simple test --mode=native --native-backend=llvm test/01_unit/app/orchestrator/server_ssh_v1_spec.spl` and `simple test --mode=native --native-backend=llvm test/03_system/app/orchestrator/feature/caret_desktop_ssh_gateway_spec.spl` once per applicable pairing. The gateway round trip must execute and pass. Retain the candidate's native process evidence, the spec verdict, and sanitized client and server receipts for the same request.
3. Start the packaged Caret Suite on the client. In its dashboard run `/orchestrator remote <config> <context> <server> <profile> <request.sdn>` with the same fixture. Verify the displayed controller identity and request UID. Exit and retain the terminal transcript plus evidence that the exchange closed. Repeat with a separate profile carrying a different host pin and verify the client refuses the connection before the gateway handles a request.
4. On Windows, run `windows_managed_host_claim_v1_spec.spl`, `windows_docker_live_process_spec.spl`, `windows_docker_primary_terminal_v4_spec.spl` and `windows_host_cleanup_disposition_v1_spec.spl` under the orchestrator feature test directory with their protected fixtures. Record the OS and image digest, credential binding, workload result, attach/detach and cleanup receipts.
5. On macOS, qualify the provider declared by the candidate against [native macOS container requirements](../../02_requirements/feature/native_macos_simple_container.md). For the signed App Sandbox route, verify helper and workload entitlements, bound PID/start identity, chosen exit, timeout, filesystem denial and cleanup. For direct Seatbelt, follow the [Seatbelt design](../../05_design/simple_container_macos_seatbelt.md) and record the exact policy and live denial evidence. Track missing macOS installed lifecycle automation as a separate test gap.
6. Record PASS, FAIL, BLOCKED or NOT_RUN per row with executed counts and evidence paths. A passing SSH inspection qualifies the read-only Caret Suite path. Report workload execution, terminal reconnect and workspace retention from their own live evidence.

The desktop SSH and native loopback specs have been authored. Native Windows and macOS runs require their own hosts, binaries and protected fixtures.

## Execution Status (Windows x64, 2026-11-29)

Executed on `Microsoft Windows NT 10.0.26300.0` (`X64`) using the Rust bootstrap seed interpreter (`C:\dev\keep\seeds\simple-local-20261129a.exe --mode=interpreter`, SHA256 `E0239005D3BD136F42876FCE568E3A88FFAF2166082800FE1D31C969668D9D34`). Follow-up fixes landed `native-build --help` exit `0` ([PR #12750](https://github.com/ormastes/simple/pull/12750)) and Windows synthetic gateway paths + `server_contexts_spec.spl` `4/4 PASS` ([PR #12748](https://github.com/ormastes/simple/pull/12748)); however, self-hosted native Windows orchestrator compilation using the Stage-3 MSVC bootstrap binary (`simple-stage3-p3to3-1.0.0-rc.68-windows-x86_64-msvc.exe`, SHA256 `35CA37211F484D4CC687E0F0242DACED83627ADD92D88A89FFEFDCB66CB7C26F`) exited `1` at cold SCV admission (`SCV-E-ADMISSION: git-event-refresh-failed` — `134–144s` git walk > `120s` bound on this loaded host), and `check-llm-caret-native-closure.shs --check` returns `BLOCKED` `simple_core_archive_not_supplied` (exit `6`), so native qualification is not claimed. Full details, hashes, timings, and root causes are recorded in the [Windows x64 Qualification Report](../../09_report/orchestrator_caret_windows_qualification_20261129.md).

| Client | Server | Test / Matrix Row | Status | Executed Counts & Notes |
| --- | --- | --- | --- | --- |
| Windows x64 | Windows x64 | Native Caret loopback spec | **BLOCKED** | `caret_native_loopback_spec.spl`: `executed=1, blocked=1` (exit `6`, unconfigured). Stage-3 native `simple-orchestrator.exe` build failed at cold SCV admission (`SCV-E-ADMISSION: git-event-refresh-failed`, exit `1` after `165.5s`). Live seed-interpreter `caret-serve` + `caret-client` loopback diagnostic succeeded (`127.0.0.1:58276`, `STATUS_EXIT=0`, `SHUTDOWN_EXIT=0`, `AFTER_STATUS_EXIT=1`), with cold start `449.75s`–`599.76s`. |
| macOS arm64 | macOS arm64 | Native Caret loopback spec | **NOT_RUN** | Requires macOS arm64 host and native binaries. |
| Windows x64 | Windows x64 | Desktop SSH spec | **BLOCKED** | `caret_desktop_ssh_gateway_spec.spl`: `executed=1, blocked=1` (exit `6`); `caret_controller_cli_acceptance_spec.spl`: `executed=6, blocked=6` (exit `6`); `caret_orchestrator_container_agy_acceptance_spec.spl`: `executed=2, blocked=2` (exit `6`) due to missing `sshd.exe`/WSL and unconfigured SSH acceptance fixtures. Unit/protocol/context baseline PASS under seed interpreter: `server_ssh_v1_spec.spl` (14/14), `caret_session_protocol_v1_spec.spl` (2/2), `host_identity_v1_spec.spl` (27/27), `orchestrator_client_spec.spl` (10/10), `orchestrator_execution_client_spec.spl` (7/7), `host_identity_store_secret_wipe_v1_spec.spl` (3/3), `host_identity_store_windows_v1_parse_spec.spl` (1/1), `windows_host_identity_v1_spec.spl` (5/5), `controller_gateway_v1_spec.spl` (36/36, PR #12748), `cs_orchestrator_windows_v1_spec.spl` (4/4, PR #12668), `server_contexts_spec.spl` (4/4, PR #12748). |
| macOS arm64 | macOS arm64 | Desktop SSH spec | **NOT_RUN** | Requires macOS arm64 host and native binaries. |
| Windows x64 | Linux ARM64 | Desktop SSH spec | **NOT_RUN** | Requires Linux ARM64 gateway host and SSH acceptance fixture. |
| macOS arm64 | Linux ARM64 | Desktop SSH spec | **NOT_RUN** | Requires macOS arm64 client and Linux ARM64 gateway host. |
| Windows x64 | Windows x64 | Windows managed Host and Docker system specs | **FAIL** | **PASS (seed interpreter):** `windows_docker_live_process_spec.spl` (1/1), `windows_docker_primary_terminal_v4_spec.spl` (7/7), `windows_host_cleanup_disposition_v1_spec.spl` (3/3), `windows_docker_control_deadline_v1_spec.spl` (4/4), `windows_docker_process_contract_spec.spl` (24/24), `windows_docker_process_runtime_spec.spl` (30/30), `windows_simple_container_adapter_recovery_v2_spec.spl` (4/4), `windows_simple_container_api_spec.spl` (5/5). **FAIL (seed interpreter):** `windows_managed_host_claim_v1_spec.spl` (0/2), `windows_host_migration_genesis_guard_v1_spec.spl` (0/1), `windows_host_retained_projection_v3_spec.spl` (0/2), `windows_journal_store_native_v1_spec.spl` (0/8), `windows_execution_origin_v4_spec.spl` (0/4), `windows_managed_stream_cleanup_v2_spec.spl` (0/2), `windows_primary_geometry_native_v2_spec.spl` (0/1) — caused by `rt_windows_private_alloc_v1` absent in Rust seed, non-elevated `C:\` ACL rejection in `wp_security_v1`, and `rt_windows_pty_owner_thread_guard_v1` stub returning `0`. |
| macOS arm64 | macOS arm64 | macOS provider and product lifecycle qualification | **NOT_RUN** | Requires macOS arm64 host and native provider binaries. |
