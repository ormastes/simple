# Plan 12 — GitHub RC + Bootstrap Phase 5 (`P5`), P5 Apps/Tools & Linux/QEMU Bug/TODO Closure (`release/1.0.0`)

**Status:** Active Execution Plan (Waves `P5A-W0`–`P5A-W4`)  
**Baseline:** `origin/release/1.0.0` @ `515b8bb723bee515e18823fc1825327427dda8e2` (2026-12-16)  
**Host:** `thor` (`aarch64-unknown-linux-gnu`, 14 cores, 122 GiB RAM, 0 swap)  
**Carbon Replan:** [plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md](plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md)  
**97-Record Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)  
**Master Plan:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

---

## 1. Purpose & Producer Admission

This plan executes bug-fix, empirical verification, and Tracking v2 (§9/§10) closure across **Bootstrap Phase 5 (`P5-S0`)**, **P5 Essential Apps (`P5-S1`)**, **P5 Essential Tools (`P5-S2`)**, **Standalone User/Developer Apps (`P5-S3`)**, **Pure-Simple Web/UI CPU (`P5-S4`)**, and **QEMU App/WM/Baremetal (`P5-S5`)** using:

1. **GitHub RC Binary (`GH-RC74-P3B`)**: `rc-1.0.0-rc.74` `simple-bootstrap-1.0.0-rc.74-linux-aarch64.spk` (`sha256: 8481e824...`, Phase-3b `simple-runtime` `sha256: ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`), downloaded and verified against `PROVENANCE.sdn`.
2. **Read-Only Preserved Stage-2 Binary (`STAGE2-97F762A`)**: For `stage=stage2`-scoped verification checks without touching `/home/yoon/dev/simple` active qualification runs.
3. **P1 Seed (`P1-SEED`)**: Strictly for `src/app/tracking/main.spl`, `spipe-docgen`, and `stage=seed` diagnostics.
4. **QEMU 8.2.2 (`qemu-system-{aarch64,x86_64}`)**: With AAVMF / OVMF firmware under honest KVM vs TCG classification.

---

## 2. Six-Subsystem Scope (`97` Records: `54` Bugs + `43` TODOs)

| Subsystem | Scope | Bugs | TODOs | Primary Closable / Fix Focus |
|---|---|---:|---:|---|
| `P5-S0` | Bootstrap P5 & eligible Linux bootstrap | 6 | 13 | `todo:1279` (`check-phase5-backend-dispatch`), `todo:1378`/`rc74_spk_runtime...`, `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16`, `todo:1269`, `todo:1281`, `todo:1397`, `todo:1403`, `todo:1375` |
| `P5-S1` | P5 Essential Apps (`devhub`, `caret`, `postgres_mimic_server`, `simple_web_server`, `ui.web`) | 11 | 5 | `caret_kimi_cli_pane...` + `todo:1310`, `llm_caret_native_closure...`, `llm_caret_http_attempt_timeout`, `todo:1280/1283`, `ui_web_connstream...`, `ui_c1_unit_nil...`, `linux_secure_server...` |
| `P5-S2` | P5 Essential Tools (`test_runner`, `build_runner`, `mcp`, `simple_lsp_mcp`) | 19 | 5 | `test_runner_directory_mode_nested_runner_kill...` + `todo:1496`, `test_runner_external_kill...`, `test_daemon_*`, `lsp_mcp_*`, `mcp_native_*`, `scv_receipt_bridge...`, `2026-12-16_mcp_run_main_spl...` |
| `P5-S3` | Standalone Apps (`office`, `package.registry`, `package`, `tracking`, `editor`, `mcpgdb`, `compiler_tools`) | 8 | 9 | `registry_client_status_bools_to_result_2026-12-16` + `todo:1485`, `office_native_sheets_render_segv_2026-12-03` + `todo:1365`, `cli_closure_required_field_init_omitted_2026-12-12`, `todo:1250`, `todo:782/784/785/786/1401` |
| `P5-S4` | Web / Browser / Headless UI CPU | 7 | 2 | `browser_engine_css_contain_size...`, `web_render_negative_z_index...`, `web_style_producer_4s...`, `js_engine_no_dom_bom...` + `todo:715` (GPU/Vulkan items kept `ENVIRONMENT_BLOCKED`) |
| `P5-S5` | QEMU App, Guest WM & Container/Orchestrator | 3 | 9 | `baremetal_image_perf_probe_no_verdict_2026-08-12` + `todo:1188`, `wm_guest_css_var...`, `todo:1163`, `todo:501`, `todo:1300`, preflight & v2 blockers for `todo:473/485/491/493/870` |

---

## 3. Closure Policy & Guardrails

1. Every fix commit touching `.spl` product code carries two distinct specs (`reproducer` + `prevention`) satisfying `scripts/check/check-fix-has-two-specs.shs`.
2. Every bug closed in `P5A-W3` carries `close_evidence reproducer=<p1>_spec.spl prevention=<p2>_spec.spl` (`scripts/check/check-bug-close-evidence.shs`), `confidence=reviewed`, `*_acceptance`, valid `*_acceptance_receipts`, and non-truncated `.md` logs.
3. Frozen `doc/08_tracking/bug/bug_db.sdn` stays byte-identical; active foreign claims (`todo:377, 752, 972, 1106`) stay untouched; all modified `.sdn` files are resealed to exactly one `.csm`.
