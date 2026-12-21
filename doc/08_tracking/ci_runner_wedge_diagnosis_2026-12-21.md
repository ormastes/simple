# CI runner wedge diagnosis — cache-main-writer provision starvation

Date: 2026-12-21
Lane: rd-b (campaign branch `work/rd-b-20261221`, base `origin/release/1.0.0`)
Blocks: todo rows 964 (live cache-writer verification) and 463 (live ci:full verification)

## Symptom (as reported)

Workflow run 50569833662 (`cache-main-writer`, main) `in_progress` 4h+ at the step
"Provision self-hosted bin/simple". Every newer run cancelled or queued behind
it; zero successful hosted runs since 2026-12-20T12:00Z.

## What the step actually is (correcting the premise)

- The job runs on **GitHub-hosted `ubuntu-24.04`** (`.github/workflows/cache-main-writer.yml:25`),
  not on a self-hosted runner. "Provision self-hosted bin/simple" means
  *bootstrapping the self-hosted Simple compiler binary* (`bin/simple`), not a
  self-hosted Actions runner.
- The step runs `sh scripts/ci/provision-cache-writer-runtime.shs`, which performs
  a **full from-scratch bootstrap**: Rust seed build (~12 min), Stage 2 native
  build (~30 min), the **Stage 2 compiler-test phase-verification matrix**
  (~3–4 h), a typed planner receipt, then a second `bootstrap-from-scratch.sh
  --bootstrap-receipt=... --deploy` invocation for Stage 3/4.

## Evidence

1. Run 50569833662 did **not** hang — it **concluded `failure` 2026-12-20T06:38:27Z**.
   The step ran 02:43:02Z→06:38:27Z (~4 h) and aborted in
   "Stage 2: compiler tests" with **status=1** (matrix reported failing rows after
   11478 s). The "stuck 4h+" observation was a mid-run snapshot of a long,
   always-failing step.
2. Run 50703684316 (2026-12-21T00:52Z) failed the same step with **status=124** —
   killed at exactly **14400 s** into the matrix. That is the campaign timeout
   after worker-fit scaling: on the 16 GiB runner the process-tree cap is
   ~8.1 GB (`host-fraction`) while a whole-build phase worker is priced ≥6.5 GiB,
   so the plan fits **1 worker** where 2 were requested →
   `bootstrap_tree_rss_timeout_scale` = 2 → row 7200 s / campaign 14400 s
   (`scripts/bootstrap/lib/tree-rss-policy.shs`, `BOOTSTRAP_TREE_RSS_TIMEOUT_SCALE_MAX=4`).
   The matrix cannot finish in that budget with 1 build thread / 1 test worker.
3. 2026-12-19 runs 50437253517 / 50445639957 / 50473412256 failed the same step
   with **status=88** — process-tree RSS watchdog kill at the ~8 GB cap. Known
   bug family: `doc/08_tracking/bug/tree_rss_floor_kills_stage2_compiler_tests_on_large_hosts_2026-10-15.md`.
4. 2026-12-20 runs 50592049432 / 50595271918 failed even earlier
   (`VERDICT — ABORTED: stage=stage2 exit=1`) — the Stage 2 native build itself.
5. **History: 0 successes in the last 200 `cache-main-writer` runs** (back to
   2026-12-07). This is chronic, not a new regression.
6. **Wedge amplification (separate from other workflows):** `cache-main-writer`
   has `concurrency: group: cache-main-writer, cancel-in-progress: false`. Main
   receives pushes every ~5–15 min; each push queues a new writer run
   (replacing its own pending run) while the in-progress doomed ~4 h run holds
   the `cache-main-writer` group. Independently, rapid pushes supersede pending
   or in-progress runs in other `push: [main]` workflows that declare their own
   `cancel-in-progress: true` concurrency groups (for example,
   `code-idiom-gates.yml` on `push: [main, master, develop]`). That is a
   separate trigger/concurrency behavior — `cache-main-writer` does **not**
   share a concurrency group with those workflows: `required-gates.yml` triggers
   on `pull_request` / `merge_group` / `workflow_dispatch` (`cancel-in-progress:
   true`); `whole-test-lanes.yml` triggers on `push: ['release/**']` (not
   `main`; `cancel-in-progress` is true except on `workflow_dispatch`); and
   `phase-ladder.yml` triggers on `push: ['release/**', release_phase3]` (not
   `main`) with `cancel-in-progress: false`.
7. **Runner registration gap (row 463):**
   `GET /repos/ormastes/simple/actions/runners` → `{"total_count":0,"runners":[]}`.
   Zero self-hosted runners are registered. Row 463's workflow
   `.github/workflows/code-idiom-gates.yml:51` has `runs-on: [self-hosted, ARM64]`,
   so its runs can never start — they sit queued with `steps=[]` until a newer
   push cancels them (already noted on row 463 by earlier lanes).

## Root cause

**Not** a hung process, no infinite wait loop, no blocking `read`, no lock file,
no `flock`, no download-without-timeout, no `gh run watch` self-wait — the
provision script and the bootstrap timeout owners are all bounded and fire
correctly (the 14400 s kill is exactly the scaled campaign budget).

Root cause, in three parts:

1. **Capacity mismatch (primary):** the full-verification from-scratch bootstrap
   does not fit the 4-core/16-GiB GitHub-hosted runner. The RSS plan fits a
   single whole-build worker (~6.5 GiB reservation vs ~8 GB tree cap), doubling
   and then exhausting the scaled time budgets; observed outcomes are RSS kills
   (88), campaign-timeout kills (124), and matrix test failures (1). Additionally,
   current main has failing Stage 2 test content (run 50569833662, status=1),
   which no runner size can paper over.
2. **Trigger/concurrency design (amplifier):** a ~4 h failing job triggered on
   every `main` push with `cancel-in-progress: false` guarantees the
   `cache-main-writer` group is permanently occupied by a doomed run, while
   rapid pushes replace its own pending run. Independently, rapid `main` pushes
   also supersede runs in other `push: [main]` workflows' own
   `cancel-in-progress: true` concurrency groups (not shared with
   `cache-main-writer`).
3. **Missing runner registration (row 463):** no `[self-hosted, ARM64]` runner
   exists, so code-idiom-gates can never execute.

## Remediation (owner-executable)

Immediate:

1. **Row 463 / code-idiom-gates:** register a self-hosted ARM64 runner with the
   labels `self-hosted, ARM64` (repo Settings → Actions → Runners), or change
   `.github/workflows/code-idiom-gates.yml:51` `runs-on` to a GitHub-hosted label
   (repo policy decision — the ARM64 choice may be deliberate for idiom checks).

cache-main-writer (pick one lane, then re-dispatch to verify):

2. **Run the writer on adequate hardware:** point `runs-on` at a runner with
   ≥8 cores / ≥32 GiB (org larger hosted runner, or a trusted self-hosted
   runner — the job only needs `contents: read` plus cache-gateway secrets; the
   fork-safety argument in the workflow comment already restricts it to
   upstream pushes). The repo's own measurements price a cold full-CLI tool
   build at 10.5–12.6 GiB per tree; the 16 GiB hosted class is structurally
   under the whole-build phase floor.
3. **Or split the provision using the repo's designed mechanism** (documented in
   `bootstrap-from-scratch.sh`, `--defer-stage2-compiler-tests`):
   job A: `bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
   --defer-stage2-compiler-tests`; job B (matrix):
   `scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=...
   --output=... --platform=... --backend=llvm`; job C: receipt +
   `--bootstrap-receipt=... --deploy`. Pass the bootstrap tree between jobs via
   the existing Cargo/bootstrap caches or an artifact. This keeps the full
   trust model while letting each job fit hosted limits.
4. Only after a healthy duration baseline exists, add an explicit
   `timeout-minutes` to the provision step so a future wedge fails fast and
   releases the `cache-main-writer` group (setting one now, without a baseline,
   would kill potentially healthy runs).
5. Until provision is green, consider throttling the writer trigger
   (e.g. `schedule` + `workflow_dispatch`, or pushes limited to
   `.github/workflows/cache-main-writer.yml` / bootstrap-relevant paths) to stop
   wasted ~4 h hosted runs and queue churn in `cache-main-writer` only (this
   will not stop rapid `main` pushes from superseding other workflows' own
   concurrency groups). Tradeoff: staler main caches while provision is broken
   anyway (it currently publishes nothing).

Re-dispatch after fixing:

```bash
gh workflow run cache-main-writer.yml --ref main
gh run watch $(gh run list --workflow cache-main-writer.yml --limit 1 --json databaseId --jq '.[0].databaseId')
```

## Prevention / known-issue notes

- This document is the known-issue note for the wedge; link it from future
  cache-main-writer changes.
- Related tracked bugs: `doc/08_tracking/bug/tree_rss_floor_kills_stage2_compiler_tests_on_large_hosts_2026-10-15.md`,
  `doc/08_tracking/bug/tree_rss_whole_build_floor_blocks_32g_hosts_2026-11-05.md`,
  `doc/08_tracking/bug/stage2_admitted_but_compiler_test_matrix_blocks_managed_resume_2026-10-24.md`,
  `doc/08_tracking/bug/bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16.md`.
- The `cache-main-writer` job has no explicit `timeout-minutes`; it currently
  allows up to the full 6 h hosted job budget (observed ~4 h per doomed attempt
  before campaign timeout/failure).
