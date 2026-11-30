# Container attribute / profile / collection plan - status 2026-11-29 (refreshed 2026-11-30)

Design source of truth: `doc/03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md` and `doc/05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md` (#12655, merged); this file records stage status only and defers to them on any conflict.

Stages: S0, P1-P8, S1-S3. Design: `doc/05_design/compiler/data/node_tree_storage.md`;
collection design: `doc/03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md`.
No earlier plan doc held a status for these stages, so this file is the status record.

## Landed on release/1.0.0
- #12479 (merge 3c0da1e921) S0: baseline green, span-insensitive parse oracle, split apply spec, promoted hash probe.
- #12774 P1/P3/P4: MC/DC specs + unknown feedback site fix.
- #12883 P6: SSpec docs for 69 specs.
- #12925 P8: compact cold record `FunctionColdAttrsV1` (`cold: FunctionColdAttrsV1?`).
- #13122 P2/P7: selected collection algorithms wired into compiler sites. Off-path RSS: MIR +0.6 to +2.6 MB; driver 24 to 28 MB lower than base. MIR parity identical. The arena promote is proven only on the interpreter (no native lane yet), so selection stays experiments-only.
- Supporting: #12769 decision/condition coverage gate; #12822 `expect_panic` matchers; #12851 panic-branch MC/DC specs; seed fixes #12941 (args evaluated once), #12957 and #12984 (`use lazy`), #13074 (option-shape guard undo log), #13125 (imported generic fn accepts class argument).

## Still open (NOT landed)
- P5 fixtures and S1/S2/S3 (native lane).
- Native arena proof for P2/P7 (native lane); until then selection stays experiments-only.
- Native `expect_panic` variant.
- `use lazy` deferral covers the interpreter lane only; the JIT lane is still eager.
- Filed bugs: `interpreter_generic_overload_candidate_never_scores_2026-11-30.md`, `seed_call_arg_operator_index_may_run_twice_2026-11-30.md`.
- Fable re-review of Opus-only PRs after Dec 4.

## Owner decisions (2026-11-29)
- Panic-only branches stay in the 95% decision-coverage denominator and are tested via `expect_panic`.
- P8 = compact optional record `cold: FunctionColdAttrsV1?`; no side table.
- Off-path RSS is fixed through seed lazy loading; AdaptiveMap is kept.
- Reviews by Opus while Fable is rate-limited until Dec 4; Fable re-reviews landed PRs afterwards.

## Blocked by environment
- Needs a native compile lane / deployed pure-Simple full-CLI binary: S1/S2/S3, pointer layouts, P5 fixtures, native arena proof for P2/P7, `expect_panic` native, `dir_sync` native smoke.
- Linux (review-only from this host): container N1 Podman.
- macOS (review-only): Seatbelt variant.
- QEMU + board (board-runnable rule): container N4 SimpleOS, Phase 3 SimpleOS pages.
