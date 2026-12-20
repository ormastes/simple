# Agent Task Breakdown — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16  
**Merge Owner & Final Reviewer:** Carbon High (`release/1.0.0` Plan 12 lane)  
**Sidecar Lanes:** `N/A` (single coordinated Carbon High lane operating in isolated worktree `/home/yoon/dev/simple-wt-p5-app-closure-20261216` to prevent `.csm` seal and shard collisions)

---

## Wave Assignments

| Wave | Branch | Scope | Exit Gate |
|---|---|---|---|
| `P5A-W0` | `work/p5-app-w0-carbon-plan-20261216` | GH RC `rc.74` admission, Plan 12 + Carbon Linux/QEMU plan + SDN inventory + SPipe docs + inventory spec | `p5_app_linux_qemu_inventory_spec` PASS, `0` stubs, PR #1 merged |
| `P5A-W1` | `work/p5-app-w1-open-fixes-20261216` | Root fixes + dual specs for open `P5-S0..S5` bugs | `check-fix-has-two-specs.shs` PASS, `direct-env-runtime-guard` PASS, PR #2 merged |
| `P5A-W2` | `work/p5-app-w2-linux-qemu-verify-20261216` | GH RC `rc.74` + Stage-2 `97f762a` + QEMU `aarch64`/`x86_64` empirical matrix + missing dual specs + receipts SDN/spec | `p5_app_linux_qemu_receipts_spec` PASS, PR #3 merged |
| `P5A-W3` | `work/p5-app-w3-tracking-db-close-20261216` | Tracking v2 `U0`–`U4`, receipts, `close_evidence`, honest closures, explicit blockers, `.csm` reseal | All 10 tracking/seal/evidence gates PASS, PR #4 merged |
| `P5A-W4` | `work/p5-app-w4-final-verify-report-20261216` | Final inventory/replan update, completion report, `/verify` audit, worktree cleanup | `/verify` PASS, PR #5 merged |
