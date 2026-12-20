---
name: optimize
description: Optimize Simple code and performance-sensitive paths using SPipe evidence and the in-repo Simple OptimizerPlugin surfaces. Use when asked to make Simple as fast as C/Go, run performance checks, remove unused logic/data, apply optimizer-plugin guidance, or improve algorithms without changing language, behavior, or user code semantics.
metadata:
  short-description: Semantics-preserving Simple optimization
---

# Simple Optimization Workflow

Use this skill for performance work. Keep the work in Simple unless the user
explicitly asks for runtime/compiler C/Rust changes.

## Hard Rules

- Preserve behavior and public API. Add or keep SPipe coverage before risky rewrites.
- Do not rewrite the feature in C/Rust to win a benchmark.
- Prefer algorithm/data-layout improvements over micro-tuning.
- Optimize elapsed time and memory together on the same workload. Record p50/p95
  time and peak/steady RSS before and after with the same host and fixture;
  record each immutable binary identity. First seek a change that improves
  both. If one metric regresses, compute
  `time_ratio = candidate_p95 / baseline_p95` and
  `memory_ratio = candidate_peak_RSS / baseline_peak_RSS`; accept a tradeoff
  only when `time_ratio + memory_ratio < 2` beyond measurement noise and each
  metric still meets its independent hard budget. Report both ratios and the
  sum. Missing measurements or a hard-budget failure cannot be offset by the
  other metric. Preserve separate startup, warm, and build rows.
  SPipe's pure `perf_joint_compare_v1` helper in
  `src/lib/common/spec/evidence/format/simulation_profile.spl` computes the
  fixed-point verdict from paired samples; release lanes still require their
  larger cohort-size gates.
- For concurrency benchmarks, keep `thread_spawn`, `cooperative_green_spawn`,
  and `multicore_green_spawn` separate. Optimize the Pure Simple path first and
  use the cross-language profile rows as evidence instead of replacing Simple
  code with Rust/C. For `multicore_green_spawn`, require
  `MulticoreGreenHandle.used_runtime_pool()` evidence before treating a row as
  Go-like M:N CPU parallelism. For `multicore_green_spawn_sliced`, require
  `MulticoreGreenSlicedHandle.used_runtime_pool()` before treating a row as
  hosted sliced-fairness evidence. Require the report to show Go `GOMAXPROCS`
  pinned to the same `CPU_WORKERS` value used by
  `multicore_green_set_parallelism`.
- Remove unused logic/data only when it is proven unused by tests, references, or
  optimizer/lint evidence.
- Do not change user-visible inputs, outputs, ordering, errors, or persistence
  formats for speed unless requirements explicitly allow it.
- If C/Go parity is not reachable in Simple because of a runtime/compiler
  blocker, record a concrete bug under `doc/08_tracking/bug/`.
- For GUI/web/2D 8K performance claims, keep a retained evidence row in
  `doc/09_report` or `doc/10_metrics` with viewport, backend, binary/source
  revision, readback mode, p50/p95 timing, RSS or memory budget, fallback state,
  and checksum/readback proof. If the host cannot produce that row, record an
  explicit blocker such as `8k-host-unavailable`; do not treat small viewport,
  software fallback, or cached replay evidence as an 8K pass.

## Required Loop

1. Establish baseline: run the relevant existing perf/spec script first.
2. Run the optimizer app on touched `.spl` files:
   `bin/simple run src/app/optimize/main.spl <file> --full --level=O3`.
   Use `simple optimize <file> --full --level=O3` only after the local binary
   exposes the top-level command. Use `--compare` only when the file is a
   runnable benchmark/program.
3. For source-pattern work, inspect or update the legacy scanner at
   `src/compiler/90.tools/perf/optimizer.spl`, but do not rely on it as the
   primary CLI while `simple optimize` is available.
4. Inspect plugin architecture before adding optimizer infrastructure:
   `src/compiler/60.mir_opt/optimizer_plugin.spl` and
   `doc/04_architecture/compiler/perf/simple_optimization_plugin.md`.
5. Optimize in this order:
   algorithmic complexity, allocation/copy removal, data layout, loop hoisting,
   dispatch reduction, then small local cleanup.
6. Rerun correctness tests and the same perf script. Compare before/after numbers.

## C-Level Target

For C/Go parity requests, use C/Go as an evidence target, not as an
implementation language. Acceptable outcomes are:

- Simple meets or beats the target with unchanged behavior.
- Simple improves but misses the target; record the remaining bottleneck and a
  measured blocker.
- The benchmark was unfair or measured different semantics; fix the harness and
  document the model difference.

## SPipe Expectations

- Add SPipe tests for any optimized path whose behavior could regress.
- Perf specs belong under `test/05_perf/`; generated/manual docs belong under
  `doc/06_spec/05_perf/`.
- Use real assertions. No `pass_todo`, empty examples, or trivial always-true
  assertions.

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
