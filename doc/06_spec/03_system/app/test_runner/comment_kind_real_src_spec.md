# Comment doctests run the examples of real library source

> The examples shipped in the standard library's own documentation must run under `simple test --spl-doctest <src file>`. The count the runner reports must equal the number of examples the extractor finds in that file, so a file whose examples silently stop being picked up cannot stay green.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Comment doctests run the examples of real library source

The examples shipped in the standard library's own documentation must run under `simple test --spl-doctest <src file>`. The count the runner reports must equal the number of examples the extractor finds in that file, so a file whose examples silently stop being picked up cannot stay green.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #test-runner-comment-kind |
| Category | Tooling |
| Status | Active |
| Source | `test/03_system/app/test_runner/comment_kind_real_src_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The examples shipped in the standard library's own documentation must run
under `simple test --spl-doctest <src file>`. The count the runner reports
must equal the number of examples the extractor finds in that file, so a
file whose examples silently stop being picked up cannot stay green.

## Scenarios

### simple test --spl-doctest on library source

#### passes every example of a multi-example library file

- The library file documents several examples
   - Exec capture: after_step
- Run the comment doctest on the library file
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val expected = extract_doctests(DATASET).len()
step("The library file documents several examples")
expect(expected).to_be_greater_than(1)
step("Run the comment doctest on the library file")
val (report, code) = run_doctest(DATASET)
expect(code).to_equal(0)
expect(report).to_contain("PASS  " + DATASET)
expect(report).to_contain("SPL Doctest: {expected} passed, 0 failed")
```

</details>

#### passes the example of a single-example library file

- Run the comment doctest on the library file
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val expected = extract_doctests(CODEC).len()
expect(expected).to_equal(1)
step("Run the comment doctest on the library file")
val (report, code) = run_doctest(CODEC)
expect(code).to_equal(0)
expect(report).to_contain("SPL Doctest: 1 passed, 0 failed")
```

</details>

#### passes the single-hash examples of a library file

- The library file documents its examples with single-hash comments
   - Exec capture: after_step
- Run the comment doctest on the library file
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val path = "src/lib/nogc_sync_mut/concurrent/channel.spl"
val expected = extract_doctests(path).len()
step("The library file documents its examples with single-hash comments")
expect(expected).to_be_greater_than(1)
step("Run the comment doctest on the library file")
val (report, code) = run_doctest(path)
expect(code).to_equal(0)
expect(report).to_contain("SPL Doctest: {expected} passed, 0 failed")
```

</details>

#### passes the example of the data loader library file

- Run supported batching through canonical source-doctest routing


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-COMMENT-KIND
step("Run supported batching through canonical source-doctest routing")
check_dataloader_example_passes()
```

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

- `REQ-TESTRUNNER-COMMENT-KIND`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7bed2f826a79bab9393cc21859afb4bccdff7056418b350bbf041f754c99e1cb`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7bed2f826a79bab9393cc21859afb4bccdff7056418b350bbf041f754c99e1cb`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7bed2f826a79bab9393cc21859afb4bccdff7056418b350bbf041f754c99e1cb`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **81/100**; effective score: **81/100**; blockers: **0**.

SSpec documentization score: 81/100
source: 03_system/app/test_runner/comment_kind_real_src_spec.spl
mirror: doc/06_spec/03_system/app/test_runner/comment_kind_real_src_spec.md (current)
findings: 9 blockers: 0
  narrative=80 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/test_runner/comment_kind_real_src_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
03_system/app/test_runner/comment_kind_real_src_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
03_system/app/test_runner/comment_kind_real_src_spec.spl:1:1: warning SSDOC-NAR-001 [narrative] (-20): missing authored purpose and audience
  why: Readers need scope, audience, and intent before executable detail.
  improve: Add authored purpose, scope, and audience facts.
03_system/app/test_runner/comment_kind_real_src_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
03_system/app/test_runner/comment_kind_real_src_spec.spl:46:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'passes every example of a multi-example library file' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/test_runner/comment_kind_real_src_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'passes the example of a single-example library file' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/test_runner/comment_kind_real_src_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'passes the single-hash examples of a library file' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/test_runner/comment_kind_real_src_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/03_system/app/test_runner/comment_kind_real_src_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
