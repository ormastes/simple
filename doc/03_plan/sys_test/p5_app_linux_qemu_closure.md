# System Test Plan — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16

---

## 1. SPipe System Specs

| Spec Path | Mirrored Manual | Purpose |
|---|---|---|
| `test/03_system/app/tracking/feature/p5_app_linux_qemu_inventory_spec.spl` | `doc/06_spec/03_system/app/tracking/feature/p5_app_linux_qemu_inventory_spec.md` | Validates Plan 12 SDN inventory schema, `P5-S0`..`P5-S5` partition, GH RC provenance pin, and closability rules. |
| `test/03_system/app/tracking/feature/p5_app_linux_qemu_receipts_spec.spl` | `doc/06_spec/03_system/app/tracking/feature/p5_app_linux_qemu_receipts_spec.md` | Validates `thor_linux_qemu_receipts.sdn` empirical counts, SHA-256 producer bindings, and honest QEMU/host blocker classifications. |
| Dual reproducer + prevention specs per Wave 1/2 fix | Mirrored `doc/06_spec/.../*_spec.md` | Satisfies `check-fix-has-two-specs.shs` and `check-bug-close-evidence.shs`. |

## 2. Mandatory Repository Gates

- `sh scripts/check/bug-db-shard.shs check` & `count`
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`
- `sh scripts/check/check-open-bug-todos.shs`
- `sh scripts/check/check-sdn-crc32-sealed.shs --root "$PWD" --rev HEAD`
- `sh scripts/check/check-todo-db-ids.shs doc/08_tracking/todo/todo_db.sdn`
- `sh scripts/check/check-tracking-db-unique-ids.shs`
- `sh scripts/check/check-sdn-row-shape.shs --range origin/release/1.0.0..HEAD`
- `sh scripts/check/check-bug-records-not-truncated.shs origin/release/1.0.0 HEAD`
- `sh scripts/audit/direct-env-runtime-guard.shs --working`
- `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
