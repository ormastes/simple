# parallel_progress_admission_spec

> Parent progress survives admission to the subsequent QEMU phase. Bounded process calls include admission time, and tracked children release once.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# parallel_progress_admission_spec

Parent progress survives admission to the subsequent QEMU phase. Bounded process calls include admission time, and tracked children release once.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/test_runner_new/parallel_progress_admission_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Parent progress survives admission to the subsequent QEMU phase. Bounded
process calls include admission time, and tracked children release once.

## Purpose and audience

For test-runner maintainers diagnosing buffered results and process-slot waits.
Scope: actual case completion classification, raw SDN receipts, bounded
admission, and real tracked child lifecycle. Requirements reuse the existing
REQ-TESTRUNNER-DISCOVERY-COVERAGE contract; no new feature plan is required.

## Preconditions

Select the actual runtime with SIMPLE_BINARY. The child launches that binary
with --version and writes bounded captures under tmp/. No QEMU guest is needed.
Keep the ordinary default pure-Simple runner; no Rust runner override is used.

## Operator workflow

Run this spec in interpreter mode with --no-db. Require eight executed examples,
eight passing examples, and no failed, blocked, skipped, or dropped examples.
The admission example reserves the only slot, verifies NOT_RUN/no child before
releasing its own lease, and restores the requested worker default. The tracked
child example waits for real completion and checks duplicate untrack is inert.

## Examples and evidence

An actual assertion failure is completed work; an admission failure or crashed
child is not. Raw receipt generation retains the admission reason without
emitting an authoritative SPEC FILE VERDICT row. A companion isolated persistence
receipt checks the saved checkpoint retains prior progress plus real green/red
outcomes, excludes unlaunched work, and preserves every raw outcome on disk.

## Verification and troubleshooting

If the child is unregistered immediately after successful spawn, inspect the
tracker's module-global array mutation boundary. Never reset the admission
counter to disguise missing ownership. If durable receipt writing fails, the
runner reports it before attempting QEMU. The P1 diagnostic reports MC/DC absent;
these results do not claim native qualification or whole-suite completion.

## Scenarios

### Durable parallel progress and admission

<details>
<summary>Advanced: carries genuine passing case outcomes</summary>

#### carries genuine passing case outcomes

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(parallel_result_is_completed(progress_result(2, 0, "", false))).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: carries genuine assertion failures without replaying unchanged red</summary>

#### carries genuine assertion failures without replaying unchanged red

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(parallel_result_is_completed(progress_result(1, 1, "", false))).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: excludes unlaunched admission failures</summary>

#### excludes unlaunched admission failures

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(parallel_result_is_completed(progress_result(0, 1, "NOT_RUN: admission", false))).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: excludes partial timed out files</summary>

#### excludes partial timed out files

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(parallel_result_is_completed(progress_result(1, 0, "", true))).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: excludes crashes and empty files</summary>

#### excludes crashes and empty files

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(parallel_result_is_completed(progress_result(0, 1, "CRASHED: child", false))).to_equal(false)
expect(parallel_result_is_completed(progress_result(0, 0, "", false))).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: retains raw failure evidence without emitting final verdict rows</summary>

#### retains raw failure evidence without emitting final verdict rows

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
val receipt = parallel_normal_receipts([progress_result(0, 1, "NOT_RUN: admission", false)])
expect(receipt).to_contain("NOT_RUN: admission")
expect(receipt.contains("SPEC FILE VERDICT:")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: bounds admission without launching a child or releasing another lease</summary>

#### bounds admission without launching a child or releasing another lease

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
proc_slot_configure_requested_workers(1)
proc_slot_acquire()
val started = time_now_micros()
val result = process_run_bounded(find_simple_binary(), ["--version"], 40, 8192)
val elapsed = (time_now_micros() - started) / 1000
val active = proc_slot_active()
proc_slot_release()
proc_slot_configure_requested_workers(8)
expect(result.0).to_equal("")
expect(result.1).to_contain("NOT_RUN: process admission deadline expired; no child launched")
expect(result.2).to_equal(-1)
expect(active).to_equal(1)
expect(elapsed).to_be_less_than(2000)
```

</details>


</details>

<details>
<summary>Advanced: registers a real child and releases its admission exactly once after wait</summary>

#### registers a real child and releases its admission exactly once after wait

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
val before = proc_slot_active()
val token = spawn_tracked_test_process(find_simple_binary(), ["--version"], "tmp/progress-tracked-version.out", "tmp/progress-tracked-version.err", 5000)
val registered = tracker_get_pids().contains(token)
val code = wait_tracked_process(token, 10000)
val after = proc_slot_active()
untrack_process(token)
expect(token).to_be_greater_than(0)
expect(registered).to_equal(true)
expect(code).to_equal(0)
expect(tracker_get_pids().contains(token)).to_equal(false)
expect(after).to_equal(before)
expect(proc_slot_active()).to_equal(before)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5e34c9ad95f80459c8b0070e19cf2e79a81ccf08826bb9038098bff3ce2ecc69`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5e34c9ad95f80459c8b0070e19cf2e79a81ccf08826bb9038098bff3ce2ecc69`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5e34c9ad95f80459c8b0070e19cf2e79a81ccf08826bb9038098bff3ce2ecc69`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/app/test_runner_new/parallel_progress_admission_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/parallel_progress_admission_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:60:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'carries genuine passing case outcomes' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:63:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'carries genuine assertion failures without replaying unchanged red' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:66:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'excludes unlaunched admission failures' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_progress_admission_spec.spl:69:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'excludes partial timed out files' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/app/test_runner_new/parallel_progress_admission_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
