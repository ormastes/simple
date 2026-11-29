# Orchestrator + Caret Suite Windows & macOS Cross-Platform Spec

Source: `test/03_system/app/llm_caret/feature/orchestrator_caret_windows_macos_spec.spl`
Plan: `doc/03_plan/agent_tasks/orchestrator_caret_windows_macos.md`
Design: `doc/05_design/orchestrator_caret_windows_macos.md`

## Scenarios

| Scenario | Check | Outcome |
|---|---|---|
| OS-aware `AgentSession` metadata & controller validation | `orchestrator_caret_pod_sdn_for_os_v1` emits `macos-seatbelt`/`macos`, `windows-docker-process`/`windows`, and `podman-rootless`/`linux`; passes `orchestrator_validate_source_v1`, `decode_agent_session`, and `local-init`/`submit` while still rejecting `macos` + `podman-rootless` and unknown `spec.template.os` keys. | Real decoder + WAL journal verification |
| Bounded crashed-list SDN serialization | 200 crashed records, 30 oversized-path records, and single escaped 60 KiB+ records serialize below 64 KiB and decode cleanly under `orchestrator_caret_parse_dict_v1`; `orchestrator_caret_write_frame_v1` rejects > 65536-byte lines. | Real strict-SDN + frame-guard verification |
| Runtime dir, store root & runner script generation | Windows uses `TEMP`/`TMP`/`LOCALAPPDATA\Temp` with forward-slash canonicalization (no `realpath` / `/private`) and writes `run.cmd`; macOS resolves `/tmp` to `/private/tmp`, writes `run.sh`, and non-macOS hosts refuse `macos-seatbelt` relaunch. | Real path, runner & relaunch verification |
| Cross-platform binary spawn discovery & command normalization | Windows prioritizes `bin/release/<triple>/simple.exe`, `bin/simple.exe`, `bin/simple.cmd` over bare `bin/simple`, normalizes uppercase `ARM64`/`AMD64`, routes `.cmd`/native `.exe` with backslashes for `cmd.exe`, and macOS prioritizes `bin/release/<arch>-apple-darwin[-macho]/simple`. | Real spawn resolution verification |
| Client path validation (`orchestrator_client`, `orchestrator_execution_client_v2`) | Windows accepts `C:\...`, `C:/...`, and UNC `\\server\share\...` while refusing drive-relative `/tmp`; POSIX accepts `/...` and rejects `C:\...`; both enforce 4096-byte limits. | Real validator verification |
| Live dashboard focus state (`cs_show_focus`) | `cs_show_focus` retains `pins` and `mru` so `cs_frame_rows` renders pinned ordering without `Nil` iteration errors; `cs_live_input_supported` returns `true` on POSIX TTY and `false` on Windows. | Real TUI render verification |

Requirements: `REQ-ORCH-WIN-MAC-001` through `REQ-ORCH-WIN-MAC-004` in
`doc/05_design/orchestrator_caret_windows_macos.md`.
