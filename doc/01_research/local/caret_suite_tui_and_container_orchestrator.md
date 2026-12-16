# Local Research — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Audited Commit:** `origin/release/1.0.0 @ 49fb9e2bc99f680eb2231195b555e13b3e9c6abe`

---

## 1. Existing Source Seams Inspected

1. **`src/app/llm_caret/cs_orchestrator_v1.spl`**:
   - Exports `cs_orchestrator_start_v1`, `cs_orchestrator_dispatch_v1`, `cs_orchestrator_remote_poll_v1`, `cs_orchestrator_remote_close_v1`, `cs_orchestrator_pane_visible_v1`, `cs_orchestrator_pane_surface_v1`.
   - Gap 1 (`L333-342`): Allowlisted child env copies `SIMPLE_HOST_CONFIG`, `SIMPLE_SERVERS_CONFIG`, `SIMPLE_SERVERS_SDN`, but omits `SIMPLE_HOST_SERVER_CONFIG`.
   - Gap 2 (`L597-656`): Dispatches `start`, `remote`, `remote-progress`, `remote-cancel`, `pane-*`, `status`, `launch`, `inspect`, `send`, `crashed`, `relaunch`, `close`, `cleanup`, `cleanup-old`, `stop`. Lacks typed worker inventory, worker-targeted launch/inspect/cancel, writer lease controls (`attach`, `take-control`, `release-control`, `pane-input`, `pane-output`, `pane-resize`, `detach`, `drain-worker`, `revoke-worker`).
2. **`src/app/orchestrator/server_config_load_v1.spl`**:
   - Resolves explicit file -> `SIMPLE_SERVERS_CONFIG` -> `SIMPLE_SERVERS_SDN` -> `SIMPLE_HOST_CONFIG` / `~/.config/simple/host.sdn` overridden by `SIMPLE_HOST_SERVER_CONFIG` -> `~/.config/simple/servers.sdn` -> `default_server_config_v1()`.
   - Gap: No injected hook interface for unit parity testing across Linux/macOS/Windows/container paths without mutating process globals; `"-"` sentinel must be normalized cleanly by callers or loader.
3. **`src/app/orchestrator/caret_session_service_v1.spl`**:
   - Binds `127.0.0.1:0`, saves `server.sdn`, runs `local-init`, handles framed TCP requests (`status`, `launch`, `inspect`, `send`, `crashed`, `relaunch`, `close`, `cleanup`, `cleanup-old`, `shutdown`).
   - Gap (`L251-290`): `launch` calls `orchestrator_local_input_command_v1(["submit", ...])` and then immediately invokes `cs_handle_command("/launch ...")` locally — no explicit worker dispatch or `--disable-direct-local` mode.
4. **`src/app/llm_caret/workbench/remote_pane_view_v1.spl` & `remote_pane_control_v1.spl`**:
   - Implements read-only V6 signed pane streaming (`agent-pane-target`, `agent-pane-claim`, `agent-pane-read`, `Unclaimed -> Ready -> Pending -> Unconfirmed / Refused / Eof`). Must stay intact as viewer-only fallback.
5. **`src/app/llm_caret/cs_main.spl` (`L1205-1576`) & `cs_dashboard.spl` (`L765-947`)**:
   - `cs_run_live` runs raw stdin read (`50ms` timeout) + `split_complete_keys` + `cs_native_keys_via` / `_cs_terminal_keys` + `cs_frame_rows` + `cs_live_paint`.
   - Gap 1: Does not emit SGR mouse reporting sequences or decode SGR mouse packets (`\x1b[<Cb;Cx;CyM/m`) before keyboard routing.
   - Gap 2: `_cs_leader_apply_via` handles `FocusMode`, `ReviewView`, `StatusInspector`, `Help`, and roster index switches, leaving `CreateAgent` (`c`), `AgentNavigator` (`a`), and `NextAttention` (`u`) unimplemented (`"leader action not available yet"`).
   - Gap 3: `cs_run_live` line `1458` unconditionally forces `focus = KeyFocus.NativeView` whenever `cs_orchestrator_pane_visible_v1(session)` is true, preventing authorized remote writers from typing or resizing.

## 2. Repository Structural & Ratchet Constraints

- **`scripts/check/check-orchestrator-controller-sosix-only.shs`**: Scans every `src/app/orchestrator/*.spl` file. Only `std.nogc_sync_mut.sosix.*`, `std.nogc_async_mut.sosix.*`, `std.sosix.*`, `std.nogc_sync_mut.fs.host_path.*`, and `std.nogc_sync_mut.io.tcp.*` are permitted for host access.
- **`scripts/check/check-orchestrator-client-sosix-only.shs`**: Enforces SoSix-only host access in `orchestrator_client.spl` and `orchestrator_execution_client_v2.spl`.
- **`scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`**: Verifies Carbon 16-pack public ABI stability. Keeping all changes under `src/app/**` guarantees zero pack bumps.
- **`doc/08_tracking/bug/orchestrator_spec_closure_18gb_2026-12-03.md`**: Pure workbench/orchestration specs must avoid importing `server_command_v1`, `validation`, or `cs_dashboard` directly so import closures stay under ~180 modules.
