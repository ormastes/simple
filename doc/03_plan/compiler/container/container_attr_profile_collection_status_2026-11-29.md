# Container attribute / profile / collection plan - status 2026-11-29

Design source of truth: `doc/03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md` and `doc/05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md` (#12655, merged); this file records stage status only and defers to them on any conflict.

Stages: S0, P1-P8, S1-S3. Design: `doc/05_design/compiler/data/node_tree_storage.md`;
collection design: `doc/03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md`.
No earlier plan doc held a status for these stages, so this file is the status record.

## Landed on release/1.0.0
- #12479 (merge 3c0da1e921) S0: baseline green, span-insensitive parse oracle, split apply spec, promoted hash probe.

## In flight (in review or fixing, NOT landed)
- P2/P7 wiring: off-path time and per-op cost equal base; off-path RSS is +9/+14 MB, pending the seed `use lazy` fix.
- P8 compact optional record `cold: FunctionColdAttrsV1?` (owner decision (b), 2026-11-29).
- P1/P3/P4 coverage, plus the `to_i64` empty-text fix.
- P6 SSpec docs: 69 specs, all >= 94.
- Coverage decision gate script.
- Seed: argument-evaluate-once fix; `use lazy` deferral (interpreter lane only, the JIT lane is still eager).
- `expect_panic` spec matcher (owner decision 2026-11-29).

## Owner decisions (2026-11-29)
- Panic-only branches stay in the 95% decision-coverage denominator and are tested via `expect_panic`.
- P8 = compact optional record `cold: FunctionColdAttrsV1?`; no side table.
- Off-path RSS is fixed through seed lazy loading; AdaptiveMap is kept.
- Reviews by Opus while Fable is rate-limited until Dec 4; Fable re-reviews landed PRs afterwards.

## Blocked by environment
- Needs a native compile lane / deployed pure-Simple full-CLI binary: S1/S2/S3, pointer layouts, P5 fixtures, `expect_panic` native, `dir_sync` native smoke.
- Linux (review-only from this host): container N1 Podman.
- macOS (review-only): Seatbelt variant.
- QEMU + board (board-runnable rule): container N4 SimpleOS, Phase 3 SimpleOS pages.
