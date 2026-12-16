# Detail Design — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16

---

## 1. Wave State Machine (`P5A-W0`..`P5A-W4`)

1. **`P5A-W0` (Inventory & Carbon Plan):** Admit GH `rc-1.0.0-rc.74` SPK, validate `phase5.shs` + `gh-tools-release` selftests, record the 97-item SDN inventory (`plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn`), SPipe docs, and `p5_app_linux_qemu_inventory_spec.spl` + manual.
2. **`P5A-W1` (Open Fixes):** Fix unclaimed open bugs (`registry_client_status_bools_to_result_2026-12-16`, `test_runner_directory_mode_nested_runner_kill_orphans_spec_group_2026-12-16`, `office_native_sheets_render_segv_2026-12-03`, `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16`, and eligible `P5-S0..S5` items) with RED->GREEN dual specs (`reproducer` + `prevention`).
3. **`P5A-W2` (Linux + QEMU Verification Matrix):** Execute native GH RC `rc.74`, Stage-2 `97f762a`, and QEMU `aarch64`/`x86_64` checks once per item; author missing dual specs for every passing bug; commit `thor_linux_qemu_receipts.sdn` + `p5_app_linux_qemu_receipts_spec.spl`.
4. **`P5A-W3` (Tracking v2 Closure & Reseal):** Apply `U0`–`U4` `reviewed` classifications (`--skip-claimed`), `*_acceptance`, `*_acceptance_receipts`, `close_evidence`, honest `bug_token_usage`/`*_effort`, `simple tracking close`, explicit `*_blockers` for residuals, and `.csm` reseal.
5. **`P5A-W4` (Final Verify & Report):** Update inventory/replan/master plan, write `doc/09_report/release/plan12_p5_app_linux_qemu_closure_completion_2026-12-16.md`, run `/verify`, land PR #5, remove worktree.

## 2. Error Handling & Rollback Rules

- Any `native-build` failure or timeout after 3 distinct attempts records `status=fail|timeout` in `thor_linux_qemu_receipts.sdn` and blocks closure (`refused_contradictory_failure` / `verification_pending`).
- Tracking mutations run atomically via `simple tracking classify/acceptance/verify/close` and `reseal-sdn-crc32.shs`, never hand-mutating `bug_db.sdn`.
