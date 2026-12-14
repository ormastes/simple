# Carbon Review & Replan — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Synchronized Baseline:** `origin/release/1.0.0` @ `49fb9e2bc99f680eb2231195b555e13b3e9c6abe`
**Source Decision Plan:** [caret_suite_tui_and_container_orchestrator_2026-12-14.md](caret_suite_tui_and_container_orchestrator_2026-12-14.md) (baseline `817586cba6b659ce9103bfb5201916aa53be5f9c`)
**Carbon Architecture v1:** [caret_suite_tui_and_container_orchestrator_carbon.md](../../../04_architecture/caret_suite_tui_and_container_orchestrator_carbon.md)
**Carbon Detail Design v1:** [caret_suite_tui_and_container_orchestrator_carbon_2026-12-14.md](../../../05_design/caret_suite_tui_and_container_orchestrator_carbon_2026-12-14.md)
**TUI Mockup Spec:** [caret_suite_tui_and_container_orchestrator_tui.md](../../../05_design/caret_suite_tui_and_container_orchestrator_tui.md)
**System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/caret_suite_tui_and_container_orchestrator_carbon.md) · [Agent Tasks](../../agent_tasks/caret_suite_tui_and_container_orchestrator_carbon.md)
**Machine-Readable Inventory:** [caret_suite_orchestrator_inventory_2026-12-14.sdn](caret_suite_orchestrator_inventory_2026-12-14.sdn)

---

## 1. Live `release/1.0.0` Carbon Baseline & Concurrent Lane Partition

- **Carbon 16-Pack DAG (`config/build/carbon_lib_packs.sdn`, `simple.carbon-lib-packs/v1`, `0` cycles):**
  - Wave 0: `simple_common` `2.9.0` (`2.9`)
  - Wave 1: `simple_nogc_sync_immut` `1.0.0`, `simple_nogc_async_immut` `1.0.1`, `simple_nogc_noalloc` `1.1.0`, `simple_gc_sync_immut` `1.0.0`, `simple_gc_async_immut` `1.0.0`
  - Wave 2: `simple_nogc_async_mut` `1.24.2`, `simple_gc_sync_mut` `1.5.1`, `simple_gc_async_mut` `2.2.0`
  - Wave 3: `simple_nogc_sync_mut` `1.41.0` (`1.41`)
  - Wave 4: `compiler_front` `1.17.2`
  - Wave 5: `compiler_hir` `2.1.0` (`2.1`)
  - Wave 6: `compiler_mir` `1.16.2` (`1.16`)
  - Wave 7: `compiler_codegen` `1.20.0` (`1.20`), `compiler_interp` `1.5.0`
  - Wave 8: `compiler_driver` `1.33.3` (`1.33`)
- **Verified Host Producers & SHA-256 Receipts (`49fb9e2bc99f`):**
  - **Admitted Pure-Simple P3 Compiler (`rc.75`):** `build/rc-qualified/rc75/simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe` (`SHA-256: 7E957CF7999B891DE91709F8F5B3837059BF17A4894A63A462D470315E20386A`, supports `compile` & `native-build`; does not expose `test` or `run`).
  - **Phase-1 Diagnostic / Source-SSpec Runner (`Dec-14 release seed`):** `build/plan6-seed-target/release/simple.exe` (`SHA-256: 4A8C8C2A52FC91711F2C009DA9FB967BEFD1FCE99F2D17189F84AABCD9B89571`, supports `test`, `run`, `lint`; labeled `P1-seed-interpreter`).
- **Concurrent Lane Partition:**
  - `C:\dev\simple\.worktrees\rc-carbon-fixes` executes an active Stage-4 build (`simple.exe`), and `C:\dev\simple` has a pre-existing dirty `.spipe/spipe` submodule gitlink.
  - All Caret Suite + Orchestrator authoring, verification, and PR staging execute inside isolated worktree `C:\dev\wt\caret-orchestrator-carbon-20261214`, never touching `.worktrees/rc-carbon-fixes` or concurrent open PRs (`#17255`, `#17256`, `#17260`, `#17262`).

---

## 2. Zero-Duplication Carbon Ownership Mapping

| Plan Seam (§2) | Canonical `release/1.0.0` Owner(s) | Carbon Pack Impact | Zero-Duplication Carbon Decision |
|---|---|---|---|
| **CS Commands & Child Env** | `src/app/llm_caret/cs_orchestrator_v1.spl` | App only (`0` lib churn) | Preserve `/orchestrator` command syntax; add allowlisted `SIMPLE_HOST_SERVER_CONFIG` forwarding and typed remote worker/pane actions behind mouse/keyboard controls. |
| **Config Resolution** | `src/app/orchestrator/server_config_load_v1.spl` | App only | Extract pure deterministic `server_config_load_with_hooks_v1` preserving exact resolution order (`explicit` -> `SIMPLE_SERVERS_CONFIG` -> `SIMPLE_SERVERS_SDN` -> `SIMPLE_HOST_CONFIG`/`host.sdn` + `SIMPLE_HOST_SERVER_CONFIG` -> default `servers.sdn` -> built-in default). |
| **Service & Worker Dispatch** | `src/app/orchestrator/caret_session_service_v1.spl`, `caret_worker_dispatch_v1.spl` | App only (SoSix-only) | Reuse `caret-serve` framed TCP/SDN listener (`127.0.0.1:0`); add `--worker-id` and `--disable-direct-local`; execute explicit worker RPC dispatch + receipt verification before any local `/launch` fallback. |
| **Gateway & Auth Contracts** | `src/app/orchestrator/controller_gateway_v1.spl`, `server_ssh_transport_v1.spl`, `host_auth_setup_command_v6.spl`, `command.spl`, `help_v1.spl` | App only | Reuse existing `gateway-stdio-v1`, `ServerSshProfileV1`, and `host-auth-setup` / `host-linux-provision` contracts; never invent a duplicate SSH credential format. |
| **Remote Pane View & Writer** | `src/app/llm_caret/workbench/remote_pane_view_v1.spl`, `remote_pane_control_v1.spl`, `remote_pane_writer_v1.spl`, `src/app/orchestrator/caret_pane_mux_v1.spl` | App only | Keep `remote_pane_view_v1` intact as signed viewer-only fallback; layer single-writer `CaretWriterLeaseV1`, bounded per-client output rings (`64` frames / `256 KiB`), input sequence deduplication, writer-only resize, and no-replay link-loss degradation. |
| **Mouse-First TUI & Setup** | `src/app/llm_caret/workbench/{mouse_router,host_picker,session_launcher,host_setup}.spl`, `leader_keys.spl`, `cs_dashboard.spl`, `cs_main.spl` | App only | Pure leaf state machines (`< 180` module closure) generating layout hit-boxes and `CaretUiActionV1` values shared by mouse, keyboard, and CLI; 24-bit TrueColor 2-char TUI badges aligned with `doc/07_guide/ui/icon_guide.md`. |

---

## 3. Seven Empirical Carbon Findings & Mandatory Corrections (`CSO-C1`–`CSO-C7`)

| ID | Empirical Finding on `release/1.0.0 @ 49fb9e2bc99f` | Mandatory Carbon Correction |
|---|---|---|
| **CSO-C1** | `cs_orchestrator_v1.spl:333-342` forwards `SIMPLE_HOST_CONFIG`, `SIMPLE_SERVERS_CONFIG`, and `SIMPLE_SERVERS_SDN`, omitting `SIMPLE_HOST_SERVER_CONFIG`, and `server_config_load_v1` rejects `-` unless normalized by callers. | Forward validated `SIMPLE_HOST_SERVER_CONFIG` in `cs_orchestrator_child_env_for_v1`, normalize `"-"` in `server_config_load_with_hooks_v1`, fail closed on invalid overrides while keeping Local operational, and enforce child endpoint parity (`CSO-01`). |
| **CSO-C2** | Importing `server_command_v1`, `validation`, or `cs_dashboard` drags a ~774-module closure (60s+ load / 18 GB on P4). Editing `src/lib/**` or `src/compiler/**` triggers Carbon pack bumps (`build-carbon-libs.shs --check-versions`). | Keep **0 edits** in `src/lib/**` and `src/compiler/**`. Author all pure UI/dispatch/writer state machines as minimal-closure leaf modules importing only `std.common.*` and `fs.host_path`, keeping unit specs under ~180 modules. |
| **CSO-C3** | `caret_session_service_v1.spl:251-290` submits local controller intent then runs `cs_handle_command("/launch ...")` directly, and has no worker-target dispatch or `--disable-direct-local` guard. | Add `CaretControllerDispatchRegistryV1` + `caret_worker_dispatch_v1.spl` (SoSix-only) with UID content-pinning, capacity/arch/freshness gating, worker RPC dispatch prior to local fallback, and explicit `--disable-direct-local` enforcement (`CSO-05`, `CSO-06`). |
| **CSO-C4** | `cs_main.spl` does not enable terminal SGR 1006 mouse tracking, `cs_dashboard.spl` lacks hit-box rects/dialogs, and `leader_keys.spl` defines `c`/`a`/`u` (`CreateAgent`, `AgentNavigator`, `NextAttention`) without wiring in `_cs_leader_apply_via`. | Add pure `mouse_router`, `host_picker`, `session_launcher` leaves with layout-revision press/release validation, topmost dialog modal clipping, Carbon 24-bit 2-char TUI badges, `80×24` safety, and `cs_main.spl` / `cs_dashboard.spl` integration (`CSO-02`, `CSO-03`). |
| **CSO-C5** | No interactive SSH host onboarding wizard or private-TTY capture-suspension contract exists in Caret workbench. | Add `workbench/host_setup.spl` modeling the 8-step `Verify -> Connect -> Check -> Review -> Provision -> Enroll -> Client -> Test` wizard with capture suspension, `NumberOfPasswordPrompts=1` (zero auto-retry), atomic rollback, 4 distinct lifecycle verbs, and zero secret persistence (`CSO-04`). |
| **CSO-C6** | `remote_pane_view_v1.spl` is strictly read-only and `cs_main.spl:1458` unconditionally forces `KeyFocus.NativeView` whenever a remote pane is visible. | Implement `caret_pane_mux_v1.spl` + `remote_pane_writer_v1.spl` supporting single-writer epoch/generation leases, bounded `64`-frame per-client queues + gap snapshot resync, input sequence dedup, writer-only resize, and no-replay link-loss degradation (`CSO-07`, `CSO-10`), retaining `remote_pane_view_v1` fallback. |
| **CSO-C7** | Local Windows host lacks Linux rootless Podman, while local LAN hosts (`192.168.1.*`) expose SSH port 22 for Stage B onboarding without persisting credentials. | Qualify Stage A on Windows multi-endpoint loopback `sim-a` + 2 clients (`CSO-08`), mark Windows host rootless Podman lane honestly as `BLOCKED` if absent, and execute Stage B (`CSO-09`) over ephemeral in-memory SSH auth to accessible `192.168.1.*` hosts with zero stored ID/password and full secret-zero teardown verification. |

---

## 4. Five-Wave Execution Blueprint (`CSO-W0` – `CSO-W4`)

| Wave | Branch (`work/cso-...`) | Scope & Owners | Carbon Pack Impact | Exit Gate |
|---|---|---|---|---|
| **CSO-W0** | `work/cso-w0-carbon-plan-config-parity-20261214` | Plan, Carbon Replan, Research/Req/NFR/Arch/TUI/Design/SysTest/AgentTasks/Inventory + `server_config_load_v1` & `cs_orchestrator_v1` P0 parity + `CSO-01` | None (`0` lib edits) | `CSO-01` + `cs_orchestrator_windows_v1_spec` PASS, repo gates PASS, PR merged |
| **CSO-W1** | `work/cso-w1-mouse-tui-host-setup-20261214` | `mouse_router`, `host_picker`, `session_launcher`, `host_setup`, `cs_dashboard` + `cs_main` mouse/leader integration + `CSO-02..04` | None (`0` lib edits) | `CSO-02`, `CSO-03`, `CSO-04` PASS, repo gates PASS, PR merged |
| **CSO-W2** | `work/cso-w2-worker-dispatch-pane-writer-20261214` | `caret_worker_dispatch_v1`, `caret_pane_mux_v1`, `remote_pane_writer_v1`, `caret_session_service_v1`, `cs_orchestrator_v1`, `cs_main` writer integration + `CSO-05..07,10` | None (`0` lib edits) | `CSO-05`, `CSO-06`, `CSO-07` (1,000 ops), `CSO-10` PASS, repo gates PASS, PR merged |
| **CSO-W3** | `work/cso-w3-stage-a-local-verification-20261214` | `cso_08_stage_a_simulated_worker_spec.spl` + live Windows loopback `sim-a` & 2-client CLI smoke | None (`0` lib edits) | `CSO-08` PASS + live `cs`/orchestrator loopback verified, PR merged |
| **CSO-W4** | `work/cso-w4-stage-b-lan-remote-orchestrator-20261214` | Live LAN SSH host discovery/setup (ephemeral in-memory auth, 0 saved creds), `CSO-09`, `help_v1.spl`, client guide, redacted evidence bundle & completion report | None (`0` lib edits) | `CSO-09` PASS, live LAN remote orchestrator driven from local CS, secret-zero check PASS, PR merged |
