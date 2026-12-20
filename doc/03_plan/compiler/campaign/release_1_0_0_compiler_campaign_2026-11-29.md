# release/1.0.0 compiler campaign - aggregate progress 2026-11-29 (refreshed 2026-11-30)

Aggregate of the active compiler plans. Per-plan detail lives in each linked
plan's Status section. "In review" and "fixing" mean NOT landed. Coverage gate
for all rows: 95% unit / decision + condition coverage. PR numbers verified with
`gh pr view` (all listed landed PRs are MERGED into `release/1.0.0`, re-checked 2026-11-30).

## 1. Container attributes / profile / collection
Plan: [status](../container/container_attr_profile_collection_status_2026-11-29.md); design source [node_attributes_release_bootstrap_2026-11-29.md](../data/node_attributes_release_bootstrap_2026-11-29.md) (#12655); design `doc/05_design/compiler/data/node_tree_storage.md`.
Progress: 8 of 12 stages landed (S0, P1-P4, P6-P8; P2/P7 interpreter-only); P5, S1-S3 open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S0 baseline | landed #12479 | green | - |
| P1/P3/P4 | landed #12774 (MC/DC specs + unknown feedback site fix) | coverage added | - |
| P2/P7 wiring | landed #13122 (selected collection algorithms wired into compiler sites); off-path RSS: MIR +0.6 to +2.6 MB, driver 24 to 28 MB lower than base; MIR parity identical; arena promote proven on interpreter only; selection stays experiments-only | - | native arena proof (native lane) |
| P5 fixtures | blocked (native lane) | - | native lane |
| P6 SSpec docs | landed #12883, 69 specs | >= 94 | - |
| P8 compact optional record | landed #12925 (`cold: FunctionColdAttrsV1?`) | - | - |
| S1/S2/S3 | blocked (native lane) | - | native lane |

## 2. Generic TLDR
Plan: [pseudo_immutable_cache_impl_plan.md section 5/6](../cache/pseudo_immutable_cache_impl_plan.md). Progress: 3 of 11 (S3-F0..F10).

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S3-F0 subst model | landed #12428 | - | - |
| S3-F1 open need + template v3 | landed #12420 | - | - |
| S3-F2 needed-instance | landed #12889 (needed-instance acquisition) | - | - |
| S3-F3..F10 | waiting on engine (owner: engine first) | - | engine S1-1..S2-1 |

## 3. Pseudo-immutable async engine
Plan: [section 6](../cache/pseudo_immutable_cache_impl_plan.md). Progress: S1 landed #12887 (async stage futures + cache daemon); native seams open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S1 async stage futures + cache daemon | landed #12887; owner accepted native risk; spec-only nodes allowed as plan nodes | - | - |
| native seams | blocked (native lane) | - | native lane |

## 4. Aspect TLDR
Plan: [aspect_tldr_async_trace_plan.md](../aspect_cache/aspect_tldr_async_trace_plan.md). Progress: AW-0b, 1-5 landed; AW-6..12 open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| AW-0b match shard + guard eval | landed #12401 | 100% decision/condition | - |
| AW-1/2 advice id v2, join point v2, section writer | landed #12426 | - | - |
| AW-3/4/5 selector, explain, weave plan | landed #12423 | - | - |
| AW-6..AW-12 | waiting on engine | - | engine |

## 5. Perf / complexity / lint
Plan: [performance_analysis_and_collection_refactoring_2026-11-18.md](../performance_analysis_and_collection_refactoring_2026-11-18.md). Progress: stages 1 (#12613), 2/9a/11, 3/4, 5/6, 7, 8/9b/10 landed; one coverage gap open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| 5/6 registry, contracts, verifier, baseline diff, CLI | landed #12481 | >= 95% | - |
| 8/9b/10 spy, LSP perf, linear-scan, COW | landed #12488 | >= 95% | - |
| 1 caller propagation + @cost + O(n^2) fixes | landed #12613 (other session) | - | - |
| 7 + cyclomatic rule + residual 1 | landed #12919 (cyclomatic rule, incremental module propagation, safe-edit hardening) | `perf_analysis_rule.spl` 93.3%, below 95% target, STILL OPEN | raise `perf_analysis_rule.spl` to >= 95% |
| 2/9a/11 (5 new lints + COLL001/006 fix) | landed #12761 | 97.3% collection_patterns; new rules 100% | - |
| 3/4 coverage | landed #12771 (+ trip-count, ref-cap, zip(view) fixes); #12813 cost_summary/caller_propagation to 100% | 100% on #12813 files | - |
| SIMD/gpu_2d lint coverage + 3 rule fixes | landed #12518 | 100% | - |

## 6. Spy / xray
Plan: [xray_v1_integration_status_2026-11-03.md](../aspect_dynload/xray_v1_integration_status_2026-11-03.md). Progress: stage 10 coverage landed (#12488); Spy CLI landed (#12829); stages 11-14 open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| 10 spy coverage | landed #12488 | >= 95% | - |
| Spy CLI (`simple spy profile`, D17 metrics, `lint --mcp-perf`, dedupe) | landed #12829 | - | - |
| Linux-only xray spec, MCP wrappers | blocked (Linux, review-only) | - | Linux host |

## 7. Seed fixes
| Item | Status | Next |
|---|---|---|
| argument-evaluate-once | landed #12941 (call args evaluated once, left to right, mut write-back kept) | filed bug `seed_call_arg_operator_index_may_run_twice_2026-11-30.md` open |
| `use lazy` deferral | landed #12957 (defers module load; fixes off-path RSS, AdaptiveMap kept) and #12984 (lazy failure counter counts only under strict init) | JIT lane still eager |
| option-shape guard undo log (perf) | landed #13074 (fixes 18x interpreter slowdown introduced by `3f3f306e454`) | - |
| imported generic fn accepts a class argument | landed #13125 (fixes regression from `5a2bdb4f376`) | filed bug `interpreter_generic_overload_candidate_never_scores_2026-11-30.md` open |

## 8. Coverage gate
| Item | Status | Next |
|---|---|---|
| decision-coverage gate script | landed #12769 (shared module decision/condition coverage gate) | wired as advisory row `push-module-decision-coverage` (`config/check/must_check_gates.sdn`, `--changed {range}`) |
| `expect_panic` spec matcher | landed #12822; panic-branch MC/DC specs landed #12851 | native variant blocked (native lane) |

## Owner decisions
- 2026-11-28: engine first; generic stages S3-F3+ and aspect AW-6+ wait for it.
- 2026-11-29: panic-only branches stay in the 95% denominator, tested via `expect_panic`.
- 2026-11-29: P8 = compact optional record `cold: FunctionColdAttrsV1?`, no side table.
- 2026-11-29: off-path RSS fixed via seed lazy loading; AdaptiveMap kept.
- Engine S1 landed with native risk accepted by the owner; spec-only nodes are allowed as plan nodes.
- P2/P7 collection selection stays experiments-only until a native arena proof exists.
- Reviews by Opus while Fable is rate-limited until Dec 4; Fable re-reviews landed Opus-only PRs after Dec 4 (still open).

## Still open
- Native-lane items blocked on a deployed native compiler: container S1-S3, P5, native arena proof for P2/P7, native `expect_panic`.
- Linux, macOS and QEMU/board host items (below).
- `perf_analysis_rule.spl` coverage 93.3% vs 95% target.
- Fable re-review of Opus-only PRs after Dec 4.
- Filed bugs: `interpreter_generic_overload_candidate_never_scores_2026-11-30.md`, `seed_call_arg_operator_index_may_run_twice_2026-11-30.md`.

## Blocked by environment
- Native compile lane / deployed pure-Simple full-CLI binary: container S1/S2/S3, pointer layouts, P5 fixtures, native arena proof for P2/P7, engine native seams, `expect_panic` native, `cli_run_lint --mcp-perf` branch, `dir_sync` native smoke.
- Linux (review-only here): xray spy Linux-only spec, MCP server wrappers, container N1 Podman.
- macOS (review-only): Seatbelt variant.
- QEMU + board (board-runnable rule): container N4 SimpleOS, Phase 3 SimpleOS pages.
