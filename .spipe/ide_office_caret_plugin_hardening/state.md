# SPipe State: ide_office_caret_plugin_hardening

## Plan Source
`doc/03_plan/release/1.0.0/ide_office_caret_suite_plugin_hardening_2026-12-20.md` (PR #18723)

## Base Revision & Runtime
- Base SHA: `4ef0a210a38` (`origin/release/1.0.0`)
- Host: `thor` (`aarch64-unknown-linux-gnu`)
- Runtime: `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; seed-interpreter diagnostic, MC/DC absent; `bin/simple` is Stage-3 compiler-only)
- Carbon pack: `simple_editor` in `config/build/caret_suite_lib_packs.sdn` (`1.0.0`, `abi_major=1, abi_minor=0`)

## Wave Progress (ALL MERGED on `release/1.0.0`)
- [x] Wave 0: Baseline inventory (`doc/09_report/release/1.0.0/ide_office_caret_baseline_2026-12-20.sdn`) across IDE (PH-09), Office Calc (PH-11), and Caret Suite (PH-13/14) — PR **#18735**
- [x] Wave 1: Shared Extension Kernel (`lifecycle_kernel.spl`, `di_aop_router.spl`, `event_backpressure.spl`, `worker_isolation.spl`, hardened `registry.spl` & `host.spl`, migrated `activation_hook_spec.spl`, PH-01..PH-08 specs) — PR **#18735** (commit `a7b78b6bf54`, merge `1cbeae453d181ed10e732b4a77cf3169b922e8ca`)
- [x] Wave 2/3 parallel lane — IDE (`capabilities.spl`, `profile_plan.spl`, `scoped_view_service.spl`, `transaction.spl`, `a2ui_bridge.spl`, PH-09) — PR **#18747** (commit `350f16b7898`, merge `7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935`)
- [x] Wave 2/3 parallel lane — Simple Office (`plugins.spl`, `word_app.spl`, `workbook_eval_context.spl`, `calc_gui_host.spl`, `calc_session_host.spl`, `access_controller.spl`, `slides_app.spl`, PH-10..PH-12) — PR **#18752** (commit `f97d2d39c50`, merge `f36ad2e7a8490d8625305758e5c31e390a41debe`)
- [x] Wave 2/3 parallel lane — Caret Suite (`caret_workbench_ext.spl`, `cs_live_host.spl`, `cs_monitor_v1.spl`, `pane_backend.spl`, `cs_gui_native_host.spl`, PH-13..PH-15 contract) — PR **#18750** (commit `0ca6513f638`, merge `53e927348635e86d9e7b264780215ebb4fd696ca`)
- [x] Wave 4: Final closure report (`doc/09_report/release/1.0.0/ide_office_caret_hardening_report_2026-12-20.md`) and cross-lane audit closure

## Verification Summary (seed-interpreter diagnostic on `thor`, MC/DC absent)
- **PR #18735 (Waves 0–1):** 11/11 new examples (`lifecycle_di_aop_spec` 5/5, `backpressure_worker_isolation_spec` 4/4, `plugin_hardening_kernel_spec` 2/2) + 85/85 regression examples PASS (`activation_hook_spec` 11/11, `registry_spec` 10/10, `browser_workbench_ext_spec` 6/6, `caret_commands_context_spec` 5/5, `deactivation_hygiene_spec` 10/10, `manifest_a2ui_v2_spec` 6/6, `manifest_v2_spec` 8/8, `runtime_security_spec` 19/19, `when_contribution_spec` 5/5, `extension_kernel_walking_skeleton_spec` 5/5); docgen `1/1 (100%), Stubs: 0/1 (0%)`; Carbon check `16 pack(s) UP_TO_DATE, version_bump_required: 0`.
- **PR #18747 (Lane B1 — IDE):** 7/7 new examples (`ide_plugin_hardening_spec` unit 6/6 + SPipe 1/1) + 89/89 regression examples PASS (13/13 suites); docgen `1/1 (100%), Stubs: 0/1 (0%)`.
- **PR #18752 (Lane B2 — Simple Office):** 9/9 new examples (`office_plugin_hardening_spec` unit 8/8 + SPipe 1/1) + 54/54 regression examples PASS (8/8 suites); docgen `1/1 (100%), Stubs: 0/1 (0%)`.
- **PR #18750 (Lane B3 — Caret Suite):** 9/9 new examples (`caret_suite_plugin_hardening_spec` unit 8/8 + SPipe 1/1) + 26/26 regression examples PASS (`caret_commands_context_spec` 5/5, `pane_backend_spec` 17/17, `cu012_status_never_flatten_spec` 4/4); docgen `1/1 (100%), Stubs: 0/1 (0%)`.

## Pre-Existing Unrelated Drifts Observed (Untouched)
- `test/01_unit/lib/editor/extensions/lifecycle_spec.spl`: 9/10 (self-contradictory `is_active("simple-language")` true/false assertion from July 31 lazy-builtin migration)
- `test/01_unit/lib/editor/extensions/manifest_sdn_spec.spl`: 10/11 (legacy quote-style manifest index-out-of-bounds)
- `test/01_unit/app/llm_caret/cs_monitor_and_broadcast_spec.spl`: fails in seed interpreter (`sys_getpid not found` in `src/lib/nogc_sync_mut/io/host_identity_store_linux_v1.spl:225:1`)
- `test/01_unit/app/office/sheets/access_controller_spec.spl`: 7/7 controller-only examples pass in <1s; last 3 examples call 20x30 `ui_tree()`/`UISession.new()` hitting pre-existing quadratic widget-registry cost in Rust seed interpreter (>4m)

## Honestly Gated / Pending Lanes (`blocked-env` or `pending-host`)
- Native Windows / ConPTY live terminal & pane input verification (PH-13)
- 24-hour backend soak & CoreMux stress qualification (PH-15)
- Live separate-host remote worker dispatch with independent receipts (PH-15)
- Stage-4 native compiler/tooling cold/warm startup, RSS & 100-cycle memory benchmarks (PH-16; `aarch64-unknown-linux-gnu` Stage-4 tools RC not yet published)
- MC/DC coverage report (seed interpreter diagnostic lacks MC/DC instrumentation)
- Formal TLA+ model check (`tlc` absent) and Lean proofs (`lean` absent) on `thor`
