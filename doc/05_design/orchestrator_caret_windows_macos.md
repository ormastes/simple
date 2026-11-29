# Cross-Platform Orchestrator & Caret Suite Design (Windows, macOS, Linux)

Status: implemented on `work/orchestrator-caret-windows-macos-20261129` (based on `release/1.0.0`).
Plan matrix: [orchestrator_caret_windows_macos.md](../03_plan/agent_tasks/orchestrator_caret_windows_macos.md).

## Problem Summary

Six cross-platform defects existed across `src/app/orchestrator/**`, `src/app/llm_caret/**`, and `AgentSession` validation:

1. **Hardcoded `AgentSession` OS & runtime class (`caret_session_service_v1.spl`, `agent_session_v1.spl`)**:
   `_orch_caret_pod_sdn_v1` hardcoded `runtimeClassRef: macos-seatbelt` and `template.os.name: linux` on every platform, while `decode_agent_template` unconditionally injected `runtimeClassName: native-container`, which `decode_pod_spec` rejects on `macos` (`unsupported_os_runtime_class`).
2. **Uncapped `crashed` / `cleanup-old` SDN replies (`caret_session_service_v1.spl`, `caret_session_protocol_v1.spl`)**:
   Serializing >= 170 crashed container records exceeded the strict SDN decoder's `max_nodes: 2048` limit or `read_line_bounded(65536)` single-line TCP frame cap.
3. **macOS Seatbelt path canonicalization on Windows & Linux (`cs_orchestrator_v1.spl`, `cs_container_lifecycle_v1.spl`, `cs_dashboard.spl`)**:
   `cs_orchestrator_default_runtime_dir_v1`, `cs_container_session_store_root_v1`, and `cs_dashboard` ignored Windows `TEMP`/`TMP`/`LOCALAPPDATA` and called `macos_seatbelt_canonical_path_v1` unconditionally, spawning `realpath` and risking `/tmp` / `/private/tmp` mangling on Windows and Linux.
4. **Windows & macOS binary discovery (`cs_orchestrator_v1.spl`, `cs_dashboard.spl`)**:
   `_cs_orch_resolve_spawn_v1` and `cs_resolve_exe("simple")` checked only `bin/simple` (a POSIX `#!/bin/sh` wrapper unlaunchable by Windows `CreateProcess`), missing `.exe`/`.cmd` and `bin/release/<triple>/simple[.exe]`, and omitted Windows env vars (`TEMP`, `TMP`, `LOCALAPPDATA`, `USERPROFILE`, `SYSTEMROOT`, `COMSPEC`, `PATHEXT`) from child spawn environments.
5. **Live PTY focus `Nil` crash (`cs_main.spl`) & smoke JSON brace collapse (`llm_caret_cli_tui_hardening_smoke.spl`)**:
   `_cs_show_focus` omitted `pins` and `mru` when constructing `CsDashboard`, leaving them `Nil` during live PTY rendering (`cannot iterate over this type: Nil`). `llm_caret_cli_tui_hardening_smoke.spl` line 88 had adjacent `}}` in a double-quoted string literal, which Simple's string lexer collapses to a single `}`.
6. **UTF-8 byte length check in `orchestrator_client.spl`**:
   `orchestrator_path_valid_v1` checked `path.len() <= 4096` (char count in interpreter mode) rather than `path.byte_len() <= 4096` (matching `orchestrator_execution_client_v2.spl`).

## Architecture & Module Changes

## Requirements

- **REQ-ORCH-WIN-MAC-001 (OS-Aware AgentSession & Strict Schema)**:
  `_orch_caret_pod_sdn_v1` / `orchestrator_caret_pod_sdn_for_os_v1` must emit host-accurate `runtimeClassRef` and `spec.template.os.name` for macOS (`macos-seatbelt`/`macos`), Windows (`windows-docker-process`/`windows`), Linux (`podman-rootless`/`linux`), and FreeBSD/SimpleOS (`native-process`), passing `validation.spl`, `local_controller.spl`, and strict `agent_session_v1.spl` (including rejecting unknown `spec.template.os` keys and rejecting `macos` + `podman-rootless`).
- **REQ-ORCH-WIN-MAC-002 (Bounded Wire Framing & Strict-SDN Replies)**:
  `orchestrator_caret_encode_crashed_reply_v1` and `cleanup-old` array serialization must enforce item (`<= 64` / `<= 128`) and byte-size budgets using encoded SDN string length (`sdn_encoded_text_size_v1`), clamping single oversized fields, and `orchestrator_caret_write_frame_v1` must reject `> 65536`-byte lines fail-closed while `caret-serve` emits `orchestrator-caret-reply-too-large` on overflow.
- **REQ-ORCH-WIN-MAC-003 (Cross-Platform Paths, Binary Discovery, Runners & Spawn)**:
  `cs_orchestrator_v1`, `cs_container_lifecycle_v1`, and `cs_dashboard` must resolve `TEMP`/`TMP`/`LOCALAPPDATA` on Windows without macOS `realpath` rewriting, normalize uppercase `ARM64`/`AMD64` architectures, prefer `.exe`/`.cmd`/`.bat` over POSIX wrappers on Windows, invoke `cmd.exe` with native backslashes (`host_path_native_for`), generate `run.cmd` for Windows `host-worktree` panes (`run.sh` on POSIX), and refuse `macos-seatbelt` relaunch on non-macOS hosts.
- **REQ-ORCH-WIN-MAC-004 (Client 4096-Byte Path Validation & Live Dashboard Focus)**:
  `orchestrator_client.spl` and `orchestrator_execution_client_v2.spl` must enforce `byte_len() <= 4096` and platform-appropriate Windows/POSIX path acceptance, and `cs_show_focus` must preserve `pins` and `mru` so live PTY dashboard rendering never crashes with `Nil` iteration.

### 1. OS-Aware `AgentSession` Generation & Template Mapping
- `orchestrator_caret_os_name_v1(host_os)` maps `macos`/`darwin` -> `macos`, `windows` -> `windows`, `freebsd` -> `freebsd`, `simpleos` -> `simpleos`, else `linux`.
- `orchestrator_caret_runtime_class_v1(host_os, launch_args)` selects `macos-seatbelt` (macOS), `windows-docker-process` (Windows), `podman-rootless` (Linux), or `native-process` (BSD/SimpleOS or explicit `--container host-process|host-worktree|native-process`).
- `agent_session_v1.spl` `decode_agent_template` maps `runtimeClassRef` (`macos-seatbelt`/`native-sandbox` -> `native-sandbox`, `host-process`/`host-worktree`/`native-process` -> `native-process`, else `native-container`) before invoking `decode_pod_spec`. Requests pairing `os.name: macos` with `podman-rootless` (`native-container`) are still rejected fail-closed with `unsupported_os_runtime_class`.

### 2. Bounded Wire Framing & Directory Path Joins
- `orchestrator_caret_join_path_for_v1` / `orchestrator_caret_join_path_v1` canonicalize separators (`\` -> `/` on Windows via `host_path_canonical_for`), trim trailing separators (preserving `/` and `X:/`), and join leaves cleanly.
- `orchestrator_caret_write_frame_v1` validates per-line length `<= 65536` bytes so oversized payloads never fail silently on `read_line_bounded(65536)`.
- `orchestrator_caret_encode_crashed_reply_v1` caps serialized records at `64` items and a `48000`-byte budget while reporting exact `crashedCount`, `returnedCount`, and `truncated` metadata. `cleanup-old` arrays are similarly bounded to `128` items / `12000` bytes per array (`36000` bytes across `eligible`/`removed`/`failures`).

### 3. Cross-Platform Runtime Dir, Container Store Root & Binary Discovery
- `cs_orchestrator_canonical_path_for_v1` and `cs_host_canonical_path_for_v1` delegate to `macos_seatbelt_canonical_path_v1` **only** on `macos`; on Windows they normalize via `host_path_canonical_for(path, "windows")` and trim trailing slashes; on Linux/BSD they trim trailing slashes.
- `cs_orchestrator_default_runtime_dir_for_v1` and `cs_container_session_store_root_for_v1` inspect `TEMP`, `TMP`, `TMPDIR`, `LOCALAPPDATA\Temp`, and `C:/Temp` on Windows, and `TMPDIR` / `/tmp` on POSIX.
- `cs_orchestrator_binary_candidates_for_v1` constructs ordered release and local binary paths per `(host_os, arch)`, preferring `.exe` / `.cmd` on Windows (omitting POSIX `bin/simple`) and `bin/release/<triple>/simple` on macOS/Linux/FreeBSD.
- `cs_orchestrator_start_v1` forwards Windows environment variables and spawns `.cmd`/`.bat` shims via `cmd.exe /d /c call`.

### 4. Client Path Validation & Live Dashboard Focus
- `orchestrator_client.spl` and `orchestrator_execution_client_v2.spl` validate paths using `byte_len() <= 4096` and expose `caret_orchestrator_validate_path_for_v1` / `caret_execution_validate_path_for_v2` for explicit platform testing (`C:\...`, `C:/...`, `\\server\share\...`, `/tmp/...`).
- `cs_main.spl` exports `cs_show_focus` (backing `_cs_show_focus`) with `pins: d.pins, mru: d.mru` preserved.

## Verification Strategy

- Automated SSpec: `test/03_system/app/llm_caret/feature/orchestrator_caret_windows_macos_spec.spl` exercises real production decoders (`validation.spl`, `local_controller.spl`, `agent_session_v1.spl`), protocol framing (`caret_session_protocol_v1.spl`, `caret_session_service_v1.spl`), path/binary resolution (`cs_orchestrator_v1.spl`, `cs_container_lifecycle_v1.spl`), client validators, and `cs_show_focus` rendering with full temp cleanup.
- Existing specs & repo gates: `caret_session_protocol_v1_spec`, `cs_container_intent_v1_spec`, `cs_container_lifecycle_v1_spec`, `cs_container_spec`, `orchestrator_client_spec`, `orchestrator_execution_client_spec`, `llm_caret_session_lifecycle_spec`, `simple_container_api_v2_spec`, `llm_caret_cli_tui_hardening_smoke.spl`, `check-orchestrator-controller-sosix-only.shs`, `direct-env-runtime-guard.shs`, `check-sdn-crc32-sealed.shs`, `check-primitive-api-added.shs`, and `check-self-review-guidance.shs`.
