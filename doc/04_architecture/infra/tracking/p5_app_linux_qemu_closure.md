# Architecture — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16

---

## 1. Component & Producer Architecture

```
+-----------------------------------------------------------------------+
|  GitHub Release rc-1.0.0-rc.74 (SHA-256 + PROVENANCE.sdn Verified)     |
|  -> build/rc-qualified/rc74/.../bin/simple (Stage-3b LLVM, aarch64)   |
+-----------------------------------+-----------------------------------+
                                    |
        +---------------------------+---------------------------+
        v                           v                           v
+---------------+         +-------------------+       +-----------------+
| P5-S0..S4     |         | Read-Only Stage-2 |       | QEMU 8.2.2      |
| Linux Native  |         | 97f762a (Stage-2  |       | aarch64 / x86_64|
| Builds & Runs |         | scoped probes)    |       | (P5-S5)         |
+-------+-------+         +---------+---------+       +--------+--------+
        |                           |                          |
        +---------------------------+--------------------------+
                                    v
        doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn
                                    |
                                    v
        Tracking v2 CLI (`src/app/tracking/main.spl` + `tracking_policy_v2.spl`)
          -> per-ID bug shards `doc/08_tracking/bug/db/<id>.sdn` + `.csm`
          -> sealed `doc/08_tracking/todo/todo_db.sdn` + `.csm`
```

## 2. Boundary & Ownership Decisions

1. **Disjoint Worktree Boundary:** Every file edit, SCV probe, and native build cache sits inside `/home/yoon/dev/simple-wt-p5-app-closure-20261216`.
2. **Claim Preservation:** Records with active foreign claims (`working@antigravity-win-rel100-736605f6`, etc.) are preserved untouched unless released/unclaimed.
3. **Pure-Simple Ownership:** App and tooling fixes live in `src/app/**` (`package.registry`, `test_runner_new/client_death_watch.spl`, `office/gui_native_host.spl`, etc.) and `scripts/resource/process-tree-rss-watchdog.pl`, keeping `scripts/bootstrap/phase5.shs` and other protected bootstrap scripts unmodified.
