# Non-Functional Requirements — Plan 12: GH RC + Bootstrap P5 & App Linux/QEMU Closure

**Feature Slug:** `p5_app_linux_qemu_closure`  
**Date:** 2026-12-16

---

## NFR Targets

| ID | Target | Verification Mechanism |
|---|---|---|
| `NFR-P5A-001` | **Concurrent-Session Isolation:** Zero mutations in `/home/yoon/dev/simple`, `build/qualification/*`, or active `pinned-src/*`; all builds and tests execute inside `/home/yoon/dev/simple-wt-p5-app-closure-20261216`. | `pwd -P` check + clean `git status` in primary checkout |
| `NFR-P5A-002` | **Seal & Schema Integrity:** `0` stale/duplicate `.csm` seals, `0` primary table width drift (`bugs=10`, `todos=11`), `0` truncated bug `.md` records, and `bug_db.sdn` byte-identical. | `check-sdn-crc32-sealed.shs`, `check-sdn-row-shape.shs`, `check-bug-records-not-truncated.shs` |
| `NFR-P5A-003` | **Evidence Honesty:** `0` `pass_todo`, `0` vacuous `expect(true).to_equal(true)`, `0` `*_spec.spl` files under `doc/06_spec`, `0` stubs in `spipe-docgen` manuals, and `0` Rust-seed or TCG-QEMU promotions to native Stage-3/4 or KVM timing PASS. | `find doc/06_spec -name '*_spec.spl'`, `spipe-docgen` output, `p5_app_linux_qemu_receipts_spec.spl` |
| `NFR-P5A-004` | **Runtime Facade & Purity Boundary:** Zero new `rt_env_get`/`rt_process_run*` calls in app leaves outside `app/io/*`, and zero new `@allow(primitive_api)` / `nil` violations. | `direct-env-runtime-guard.shs --working`, `check-primitive-api-added.shs` |
