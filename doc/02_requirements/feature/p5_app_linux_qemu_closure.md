# Feature Requirements — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16  
**Status:** Active (Plan 12)

---

## Requirements

| ID | Requirement | Verification |
|---|---|---|
| `REQ-P5A-001` | Admit and use the SHA-256-verified GitHub RC `rc-1.0.0-rc.74` `linux-aarch64` Phase-3b compiler (`PROVENANCE.sdn` bound) as the primary native producer on `thor`, paired with read-only Stage-2 `97f762a` where `stage=stage2` is required. | `p5_app_linux_qemu_inventory_spec.spl`, `thor_linux_qemu_receipts.sdn` |
| `REQ-P5A-002` | Maintain an explicit 97-record machine-readable SDN inventory (`plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn`) across `P5-S0` (Bootstrap P5), `P5-S1` (P5 Essential Apps), `P5-S2` (P5 Essential Tools), `P5-S3` (Standalone Apps), `P5-S4` (Web/UI CPU), and `P5-S5` (QEMU App/WM/Baremetal), classifying Linux+QEMU closability per item. | `p5_app_linux_qemu_inventory_spec.spl` |
| `REQ-P5A-003` | Fix unclaimed pure-Simple / Linux / Bootstrap-P5 open defects in scope (`registry_client_status_bools_to_result_2026-12-16`, `test_runner_directory_mode_nested_runner_kill_orphans_spec_group_2026-12-16`, `office_native_sheets_render_segv_2026-12-03`, `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16`, and eligible `P5-S0..S5` open items) with distinct reproducer and prevention specs. | `check-fix-has-two-specs.shs`, `direct-env-runtime-guard.shs` |
| `REQ-P5A-004` | Execute empirical Linux native (`GH-RC74-P3B` / `STAGE2-97F762A`) and QEMU (`qemu-system-{aarch64,x86_64}`) checks across `P5-S0`..`P5-S5` and record verifiable receipts in `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`. | `p5_app_linux_qemu_receipts_spec.spl` |
| `REQ-P5A-005` | Close every verified eligible bug and TODO strictly through Tracking v2 (`classification`, `scope_selectors`, `acceptance`, `acceptance_receipts`, `close_evidence`, honest `bug_token_usage`/`*_effort`, `simple tracking close`), preserving frozen `bug_db.sdn`, active foreign claims, and `.csm` seals. | `check-bug-close-evidence.shs`, `check-sdn-crc32-sealed.shs`, `bug-db-shard.shs` |
| `REQ-P5A-006` | Keep off-host, GPU/Vulkan/Display, Podman, Stage-4-FullCLI, and non-KVM timing rows honestly open/blocked with reviewed `*_blockers` and exact resume commands in the Carbon Linux+QEMU plan. | `plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md` |
