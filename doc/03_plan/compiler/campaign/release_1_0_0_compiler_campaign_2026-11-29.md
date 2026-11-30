# release/1.0.0 compiler campaign - aggregate progress 2026-11-29

Aggregate of the active compiler plans. Per-plan detail lives in each linked
plan's Status section. "In review" and "fixing" mean NOT landed. Coverage gate
for all rows: 95% unit / decision + condition coverage. PR numbers verified with
`gh pr view` (all listed landed PRs are MERGED).

## 1. Container attributes / profile / collection
Plan: [status](../container/container_attr_profile_collection_status_2026-11-29.md); design source [node_attributes_release_bootstrap_2026-11-29.md](../data/node_attributes_release_bootstrap_2026-11-29.md) (#12655); design `doc/05_design/compiler/data/node_tree_storage.md`.
Progress: 1 of 12 stages landed (S0; P1-P8, S1-S3 open).

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S0 baseline | landed #12479 | green | - |
| P1/P3/P4 | in review (+ `to_i64` empty-text fix) | coverage added | land |
| P2/P7 wiring | in review; off-path time/per-op = base, RSS +9/+14 MB | - | seed `use lazy` fix |
| P5 fixtures | blocked (native lane) | - | native lane |
| P6 SSpec docs | in review, 69 specs >= 94 | >= 94 | land |
| P8 compact optional record | in review (`cold: FunctionColdAttrsV1?`) | - | land |
| S1/S2/S3 | blocked (native lane) | - | native lane |

## 2. Generic TLDR
Plan: [pseudo_immutable_cache_impl_plan.md section 5/6](../cache/pseudo_immutable_cache_impl_plan.md). Progress: 2 of 11 (S3-F0..F10).

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S3-F0 subst model | landed #12428 | - | - |
| S3-F1 open need + template v3 | landed #12420 | - | - |
| S3-F2 needed-instance | in review, BLOCK, fixing (args_id binding, lowercase `any`) | - | fix, re-review |
| S3-F3..F10 | waiting on engine (owner: engine first) | - | engine S1-1..S2-1 |

## 3. Pseudo-immutable async engine
Plan: [section 6](../cache/pseudo_immutable_cache_impl_plan.md). Progress: 0 landed; S1-1, S1-2 (partial), S1-3, S1-5, S2-1 in review.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| S1-1/S1-2/S1-3/S1-5/S2-1 | in review; `aot_compile` and main `stage_lower_hir` stay direct | - | wire them |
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
Plan: [performance_analysis_and_collection_refactoring_2026-11-18.md](../performance_analysis_and_collection_refactoring_2026-11-18.md). Progress: stages 1 (#12613), 2/9a/11, 5/6, 8/9b/10 landed; rest in review.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| 5/6 registry, contracts, verifier, baseline diff, CLI | landed #12481 | >= 95% | - |
| 8/9b/10 spy, LSP perf, linear-scan, COW | landed #12488 | >= 95% | - |
| 1 caller propagation + @cost + O(n^2) fixes | landed #12613 (other session) | - | - |
| 7 + cyclomatic rule + residual 1 | rebasing onto #12613 | - | land |
| 2/9a/11 (5 new lints + COLL001/006 fix) | landed #12761 | 97.3% collection_patterns; new rules 100% | - |
| 3/4 coverage | in review | - | land |
| SIMD/gpu_2d lint coverage + 3 rule fixes | landed #12518 | 100% | - |

## 6. Spy / xray
Plan: [xray_v1_integration_status_2026-11-03.md](../aspect_dynload/xray_v1_integration_status_2026-11-03.md). Progress: stage 10 coverage landed (#12488); stages 11-14 open.

| Stage | Status | Coverage | Next |
|---|---|---|---|
| 10 spy coverage | landed #12488 | >= 95% | - |
| Spy CLI (`simple spy profile`, D17 metrics, `lint --mcp-perf`, dedupe) | in review | - | land |
| Linux-only xray spec, MCP wrappers | blocked (Linux, review-only) | - | Linux host |

## 7. Seed fixes
| Item | Status | Next |
|---|---|---|
| argument-evaluate-once | in review | land |
| `use lazy` deferral | review BLOCK (failed-load error lost on 2nd use, top-level init error swallowed, worker threads miss pending names), fixing | fix, re-review; then JIT lane |

## 8. Coverage gate
| Item | Status | Next |
|---|---|---|
| decision-coverage gate script | in review | land + manifest row |
| `expect_panic` spec matcher | in review | land; native variant blocked (native lane) |

## Owner decisions
- 2026-11-28: engine first; generic stages S3-F3+ and aspect AW-6+ wait for it.
- 2026-11-29: panic-only branches stay in the 95% denominator, tested via `expect_panic`.
- 2026-11-29: P8 = compact optional record `cold: FunctionColdAttrsV1?`, no side table.
- 2026-11-29: off-path RSS fixed via seed lazy loading; AdaptiveMap kept.
- Reviews by Opus while Fable is rate-limited until Dec 4; Fable re-reviews landed PRs after.

## Blocked by environment
- Native compile lane / deployed pure-Simple full-CLI binary: container S1/S2/S3, pointer layouts, P5 fixtures, engine native seams, `expect_panic` native, `cli_run_lint --mcp-perf` branch, `dir_sync` native smoke.
- Linux (review-only here): xray spy Linux-only spec, MCP server wrappers, container N1 Podman.
- macOS (review-only): Seatbelt variant.
- QEMU + board (board-runnable rule): container N4 SimpleOS, Phase 3 SimpleOS pages.
