# Simple Orchestrator & Caret Suite — Cross-Platform Windows & macOS Plan

Status: active verification & implementation matrix for `src/app/orchestrator/**`
and `src/app/llm_caret/**` across Windows, macOS, and Linux.
Parent status doc: [simple_orchestrator_status_20261126.md](simple_orchestrator_status_20261126.md)
Design doc: [orchestrator_caret_windows_macos.md](../../05_design/orchestrator_caret_windows_macos.md)
System spec: [orchestrator_caret_windows_macos_spec.spl](../../../test/03_system/app/llm_caret/feature/orchestrator_caret_windows_macos_spec.spl)

## Scope & Ownership

- **Owner:** Orchestrator + Caret Suite cross-platform lane (`work/orchestrator-caret-windows-macos-20261129`).
- **Sidecar lanes:** `N/A` (focused cross-platform fixes and deterministic SSpec verification across shared `orchestrator`/`llm_caret` owners).
- **Merge owner & final reviewer:** Lane owner + independent `research` subagent review of `git diff origin/release/1.0.0..HEAD`.

## Cross-Platform Verification & Implementation Matrix

| Area | Windows Behavior | macOS Behavior | Linux Behavior | Status | Verification |
|---|---|---|---|---|---|
| `AgentSession` SDN metadata (`caret_session_service_v1.spl`, `agent_session_v1.spl`) | `runtimeClassRef: windows-docker-process`, `template.os.name: windows` | `runtimeClassRef: macos-seatbelt`, `template.os.name: macos`, `decode_agent_template` maps `macos-seatbelt` -> `native-sandbox` | `runtimeClassRef: podman-rootless`, `template.os.name: linux` | Fixed | `orchestrator_caret_windows_macos_spec.spl` + `validation.spl` + `local_controller.spl` |
| Bounded SDN frame & crashed list (`caret_session_service_v1.spl`, `caret_session_protocol_v1.spl`) | Single-line frame <= 64 KiB, crashed items capped at 64 + 48 KB budget (`truncated` flag) | Same | Same | Fixed | `orchestrator_caret_windows_macos_spec.spl` (200-record & oversized-record tests) |
| Runtime & container store paths (`cs_orchestrator_v1.spl`, `cs_container_lifecycle_v1.spl`, `cs_dashboard.spl`) | Resolves `TEMP`/`TMP`/`LOCALAPPDATA\Temp`, converts `\` -> `/` via `host_path_canonical_for`, never invokes `macos_seatbelt_canonical_path_v1` | Uses `macos_seatbelt_canonical_path_v1` so `/tmp` and `/private/tmp` match consistently | Uses `TMPDIR` or `/tmp` cleanly without `/private` rewrite | Fixed | `orchestrator_caret_windows_macos_spec.spl` + `cs_container_lifecycle_v1_spec.spl` |
| Binary discovery (`cs_orchestrator_v1.spl`, `cs_dashboard.spl`) | Checks `.exe`/`.cmd` and `bin/release/<triple>/simple.exe`; skips POSIX `bin/simple` shell script; spawns `.cmd` via `cmd.exe /d /c call` | Checks `bin/release/<arch>-apple-darwin[-macho]/simple`, `macos-arm64/simple`, `bin/simple`, `SIMPLE_BINARY`, `SIMPLE_ORCHESTRATOR_BINARY` | Checks `bin/release/<arch>-unknown-linux-gnu/simple`, `bin/simple` | Fixed | `orchestrator_caret_windows_macos_spec.spl` |
| Client path validation (`orchestrator_client.spl`, `orchestrator_execution_client_v2.spl`) | Accepts `C:\...`, `C:/...`, `\\server\share\...`; rejects drive-relative `/tmp`, relative paths, control chars, `> 4096` UTF-8 bytes | Accepts `/...`; rejects `C:\...`, relative paths, `> 4096` UTF-8 bytes | Same as macOS | Fixed | `orchestrator_client_spec.spl` + `orchestrator_execution_client_spec.spl` + `orchestrator_caret_windows_macos_spec.spl` |
| Caret TUI live dashboard focus (`cs_main.spl`) | `cs_live_input_supported("windows", ...)` returns `false` (plain loop); `_cs_show_focus` preserves `pins`/`mru` | `cs_show_focus` preserves `pins` and `mru` so live PTY redraws never fail with `cannot iterate over Nil` | Same as macOS | Fixed | `orchestrator_caret_windows_macos_spec.spl` |
| Smoke JSON brace escape (`llm_caret_cli_tui_hardening_smoke.spl`) | Avoids `}}` double-brace lexer collapse in JSON fixture | Same | Same | Fixed | `llm_caret_cli_tui_hardening_smoke.spl` |
| External fixture `BLOCKED` handling (`simple_container_api_v2_spec.spl`) | Reports `pending("BLOCKED: ...")` when `build/simple-container-api/windows-case.sdn` absent | Reports `pending("BLOCKED: ...")` when fixture absent | Reports `pending("BLOCKED: ...")` when `linux-case.sdn` absent | Verified | `simple_container_api_v2_spec.spl` |
| SoSix boundary & repo gates | All `src/app/orchestrator/*.spl` access host only via SoSix aliases | Same | Same | Verified | `check-orchestrator-controller-sosix-only.shs` + `direct-env-runtime-guard.shs` + `check-primitive-api-added.shs` |
