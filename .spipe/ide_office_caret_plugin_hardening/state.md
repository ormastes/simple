# SPipe State: ide_office_caret_plugin_hardening

## Plan Source
`doc/03_plan/release/1.0.0/ide_office_caret_suite_plugin_hardening_2026-12-20.md` (PR #18723)

## Base Revision & Runtime
- Base SHA: `4ef0a210a38` (`origin/release/1.0.0`)
- Host: `thor` (`aarch64-unknown-linux-gnu`)
- Runtime: `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; seed-interpreter diagnostic, MC/DC absent; `bin/simple` is Stage-3 compiler-only)
- Carbon pack: `simple_editor` in `config/build/caret_suite_lib_packs.sdn` (`1.0.0`, `abi_major=1, abi_minor=0`)

## Wave Progress
- [x] Wave 0: Baseline inventory (`doc/09_report/release/1.0.0/ide_office_caret_baseline_2026-12-20.sdn`) across IDE (PH-09), Office Calc (PH-11), and Caret Suite (PH-13/14)
- [x] Wave 1: Shared Extension Kernel (`lifecycle_kernel.spl`, `di_aop_router.spl`, `event_backpressure.spl`, `worker_isolation.spl`, hardened `registry.spl` & `host.spl`, migrated `activation_hook_spec.spl`, PH-01..PH-08 specs)

## Wave 1 Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `lifecycle_di_aop_spec.spl`: 5/5 PASS (incl. 1,000-command O(1) index, concurrent ticket, rollback, hot replace, stale completion, reverse scope disposal, DI/AOP)
- `backpressure_worker_isolation_spec.spl`: 4/4 PASS (ordered FIFO, full-lane refusal, coalescing, slow-mailbox resync, cycle depth, honest `Unavailable` worker, fault quarantine)
- `plugin_hardening_kernel_spec.spl`: 2/2 PASS
- `activation_hook_spec.spl`: 11/11 PASS (2 assertions migrated to atomic rollback & fresh-generation reactivation contract)
- Regressions PASS: `registry_spec` (10/10), `browser_workbench_ext_spec` (6/6), `caret_commands_context_spec` (5/5), `deactivation_hygiene_spec` (10/10), `manifest_a2ui_v2_spec` (6/6), `manifest_v2_spec` (8/8), `runtime_security_spec` (19/19), `when_contribution_spec` (5/5), `extension_kernel_walking_skeleton_spec` (5/5)
- Known pre-existing drifts (untouched): `lifecycle_spec.spl` (9/10 — self-contradictory `is_active("simple-language")` true/false assertion from July 31 lazy-builtin migration); `manifest_sdn_spec.spl` (10/11 — legacy quote-style manifest index-out-of-bounds)
- [ ] Wave 2/3 parallel lane — IDE (`capabilities.spl`, `profile_plan.spl`, `scoped_view_service.spl`, `transaction.spl`, `a2ui_bridge.spl`, PH-09)
- [ ] Wave 2/3 parallel lane — Simple Office (`plugins.spl`, `formula.spl`/`function_registry.spl`, `calc_gui_host.spl`, `calc_session_host.spl`, `access_controller.spl`, `word_app.spl`, `slides_app.spl`, PH-10..PH-12)
- [ ] Wave 2/3 parallel lane — Caret Suite (`caret_workbench_ext.spl`, `cs_live_host.spl`, `cs_monitor_v1.spl`, `pane_backend.spl`, `cs_gui_native_host.spl`, PH-13..PH-15)
- [ ] Wave 4: Performance/soak summary, cross-lane audits, final report & PR closure (PH-16)
