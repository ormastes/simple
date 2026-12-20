# in_development_policy_spec

> One shared development-policy owner neutralizes genuine expected case failures while preserving explicit-file failures and every infrastructure failure.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# in_development_policy_spec

One shared development-policy owner neutralizes genuine expected case failures while preserving explicit-file failures and every infrastructure failure.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/test_runner_new/in_development_policy_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

One shared development-policy owner neutralizes genuine expected case failures
while preserving explicit-file failures and every infrastructure failure.

## Purpose and audience

For maintainers of sequential and parallel test orchestration. Requirements
reuse REQ-SSPEC-UNIT. Raw execution receipts remain authoritative and immutable;
the separate policy receipt records only the suite verdict.

## Preconditions

The real unfinished builder spec supplies its development annotation. This unit
constructs policy inputs and does not claim they are real native or BDD receipts.
The companion actual controls separately run sweep, explicit, and missing-BDD
cases through the real parallel owner.

## Operator workflow

Run in interpreter mode with --no-db. Require four passing unit examples.
Check expected assertion failures, explicit-file honesty, infrastructure errors,
and abnormal native completion or empty execution. The real controls must retain
raw failed counts and captures even when the suite verdict is neutralized.

## Expected results and troubleshooting

Only the parser's recognized assertion-failure protocol can be neutralized.
Timeout, crash, setup, ABI, missing BDD, resource, omission and abnormal completion
remain failures. Empty execution is never synthesized as development progress.
Policy persistence fails closed without deleting raw evidence.

## Evidence limits

P1 reports MC/DC absent. Synthetic policy inputs are not qualified BDD evidence
and this focused lane does not qualify native production or the whole suite.

## Scenarios

### Strict shared development policy

<details>
<summary>Advanced: neutralizes only a genuine recognized expected case failure</summary>

#### neutralizes only a genuine recognized expected case failure

- Apply sweep policy to a recognized case-failure protocol
   - Expected: decision.adjusted.passed equals `0`
   - Expected: decision.adjusted.failed equals `0`
   - Expected: decision.adjusted.in_development equals `1`
   - Expected: raw.failed equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Apply sweep policy to a recognized case-failure protocol")
val raw = development_policy_raw("✗ unfinished case")
val decision = in_development_decision(raw.path, parse_test_args(["--all"]), raw)
expect(decision.adjusted.passed).to_equal(0)
expect(decision.adjusted.failed).to_equal(0)
expect(decision.adjusted.in_development).to_equal(1)
expect(raw.failed).to_equal(1)
```

</details>


</details>

<details>
<summary>Advanced: preserves explicit-file negative results honestly</summary>

#### preserves explicit-file negative results honestly

- Keep an explicit target's expected failure as a real failure
   - Expected: decision.explicit_file is true
   - Expected: decision.adjusted.failed equals `1`
   - Expected: decision.adjusted.in_development equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Keep an explicit target's expected failure as a real failure")
val raw = development_policy_raw("✗ unfinished case")
val decision = in_development_decision(raw.path, parse_test_args([raw.path, "--all"]), raw)
expect(decision.explicit_file).to_equal(true)
expect(decision.adjusted.failed).to_equal(1)
expect(decision.adjusted.in_development).to_equal(0)
```

</details>


</details>

<details>
<summary>Advanced: does not neutralize setup ABI resource crash timeout or missing BDD failures</summary>

#### does not neutralize setup ABI resource crash timeout or missing BDD failures

- Reject infrastructure protocols under the same genuine annotation
   - Expected: decision.adjusted.failed equals `1`
   - Expected: decision.adjusted.in_development equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Reject infrastructure protocols under the same genuine annotation")
for error in ["ERROR: setup failed", "NOT_RUN: ABI unavailable", "RESOURCE: memory refused", "CRASHED: child signal", "TIMEOUT: deadline", "test-runner: structured BDD evidence unavailable", "NATIVE-CACHE-CLEANUP-FAILED: quarantine", ""]:
    val raw = development_policy_raw(error)
    val decision = in_development_decision(raw.path, parse_test_args(["--all"]), raw)
    expect(decision.adjusted.failed).to_equal(1)
    expect(decision.adjusted.in_development).to_equal(0)
```

</details>


</details>

<details>
<summary>Advanced: rejects abnormal completion even after a case marker and rejects empty execution</summary>

#### rejects abnormal completion even after a case marker and rejects empty execution

- Keep native timeout evidence and zero-execution states unneutralized
   - Expected: decision.adjusted.failed equals `1`
   - Expected: decision.adjusted.in_development equals `0`
   - Expected: in_development_decision(empty.path, parse_test_args(["--all"]), empty).adjusted.in_development equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Keep native timeout evidence and zero-execution states unneutralized")
var raw = development_policy_raw("✗ case marker before timeout")
raw.process_completion = Some(ProcessCompletionV1(pid: 1, process_generation: 1, exit_code: 124, signal_number: 0, tree_reaped: true, timed_out: true, cancelled: true, stdout_digest: "", stderr_digest: "", transport_execution_digest: ""))
val decision = in_development_decision(raw.path, parse_test_args(["--all"]), raw)
expect(decision.adjusted.failed).to_equal(1)
expect(decision.adjusted.in_development).to_equal(0)
val empty = TestFileResult(path: raw.path, passed: 0, failed: 0, skipped: 0, pending: 0, duration_ms: 0, setup_ms: 0, error: "", timed_out: false, cached: false)
expect(in_development_decision(empty.path, parse_test_args(["--all"]), empty).adjusted.in_development).to_equal(0)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT.`
- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `534da926e3c480698d9664f7a7a125bd2d2325d06e7ca2f0f45b0265345fab81`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `534da926e3c480698d9664f7a7a125bd2d2325d06e7ca2f0f45b0265345fab81`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `534da926e3c480698d9664f7a7a125bd2d2325d06e7ca2f0f45b0265345fab81`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/app/test_runner_new/in_development_policy_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/in_development_policy_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/in_development_policy_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/in_development_policy_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 11 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/test_runner_new/in_development_policy_spec.spl:51:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'neutralizes only a genuine recognized expected case failure' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/in_development_policy_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves explicit-file negative results honestly' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/in_development_policy_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not neutralize setup ABI resource crash timeout or missing BDD failures' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/test_runner_new/in_development_policy_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/app/test_runner_new/in_development_policy_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
