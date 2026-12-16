# Domain Research — Tracking v2 Closure, GH RC Producer Lineage & QEMU Honesty

**Date:** 2026-12-16  
**Scope:** Tracking v2 §9/§10 closure rules, GH RC binary provenance, and QEMU functional vs native-timing qualification.

---

## 1. Tracking v2 Single-Lane Closure Invariant

Per `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`:
- A single-lane pass closes an item globally (`allowed_common_global`) **only** when `applicability == common`, `confidence == reviewed`, `review_ref` and `root_owner_ref` are non-empty, `>= 1` `*_acceptance` row exists, `>= 1` matching valid passing receipt (`source_sha != ""`, `evidence_ref != ""`, `executed_count > 0`, `environment_id != ""` for execution policies) is recorded, and **zero** `fail` receipts exist.
- `platform_specific`, `multi_platform`, `configuration_specific`, and `environment_specific` items require `>= 1` normalized `*_scope_selectors` row and matching route receipts (`allowed_route_complete`).
- `allowed_common_global` never waives independent platform release qualification suites.

## 2. GitHub RC Binary & SCV Admission Constraints

- Using an officially published GitHub RC binary (`rc-1.0.0-rc.74`) avoids Rust-seed substitution while keeping compiler lineage reproducible via SHA-256 + `PROVENANCE.sdn`.
- Pure-Simple `native-build` runs SCV source-inventory admission, which rejects entry/source directories outside the Git checkout root (`SCV-E-ADMISSION: source-inventory-scope-unsupported`). Verification probes must therefore live inside the worktree (`build/p5-probes/` or `test/...`) and temporary probes must be cleaned prior to commit.

## 3. QEMU Execution & Acceleration Contract

- Per `.claude/skills/spipe.md`: matching host/guest ISA (`aarch64` on `thor`) only qualifies native timing claims when `-accel kvm` is actually used and verified in the retained argv + serial artifact.
- Cross-ISA QEMU (`x86_64` OVMF, `riscv64`/`riscv32` OpenSBI, `i386`, `arm`) runs under `-accel tcg` on `thor` and qualifies functional/boot/protocol correctness only — never native hardware p95 latency.
- Missing host prerequisites (`vulkaninfo` 0 ICDs, no `DISPLAY`, no `podman`, no `qemu-img`/`xorriso`/`mcopy`/`OVMF32`) remain `ENVIRONMENT_BLOCKED` in `*_blockers` rather than skipped or waived.
