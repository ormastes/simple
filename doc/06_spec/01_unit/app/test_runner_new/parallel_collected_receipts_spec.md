# parallel_collected_receipts_spec

> Per-child receipts preserve actual green, red, and timeout classifications without waiting for the complete parallel pool or claiming resume progress.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# parallel_collected_receipts_spec

Per-child receipts preserve actual green, red, and timeout classifications without waiting for the complete parallel pool or claiming resume progress.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Per-child receipts preserve actual green, red, and timeout classifications
without waiting for the complete parallel pool or claiming resume progress.

## Purpose and audience

For test-runner maintainers recovering a bounded campaign. Requirements reuse
REQ-TESTRUNNER-DISCOVERY-COVERAGE. One durable SDN file belongs to each inventory
index, with one invocation manifest binding the runtime, options and request.

## Preconditions

Select the pure-Simple runtime and source tree. This unit reference serializes
three controlled outcomes; it does not forge real child completion evidence.
The companion real-child probe separately executes success, red and timeout
fixtures and checks the actual collected files against returned outcomes.

## Operator workflow

Run this spec in interpreter mode with --no-db and require three real passing
examples. Inspect the serialized count and class fields in each folded case.
For the separate child probe, supply the externally pinned request reference
once via SIMPLE_TEST_RECEIPT_REQUEST and retain the printed invocation folder.

## Expected results and troubleshooting

A genuine assertion failure remains red. A timeout has no passing count and
retains timeout evidence. Missing owned completion is recorded unavailable,
never invented. Durable persistence failure keeps captures and blocks further
admission; unresolved cleanup retains the reservation and original captures.
Each receipt is written after ownership validation and before verified cleanup.
Non-OK results also retain bounded raw stdout, stderr and available structured
BDD bytes under the invocation directory. Receipt paths are relative to that
directory, with availability true only after durable copy succeeds. Originals
remain available too; recovery therefore does not depend on runtime temp-file
lifetime. Full omission records retain reasons, prerequisites, owners, artifact
paths and resume commands; a synthetic codec test does not qualify BDD evidence.

## Evidence limits

The seed reports MC/DC absent. These focused results do not qualify native
execution or claim that the whole suite ran. No automatic checkpoint progress
is synthesized from per-child files; external reconciliation owns that decision.

## Scenarios

### Per-collected child receipt serialization

<details>
<summary>Advanced: records actual success counts without inventing completion proof</summary>

#### records actual success counts without inventing completion proof

- Serialize one passing result and its inventory identity


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Serialize one passing result and its inventory identity")
val encoded = collected_result_receipt(journal_outcome(1, 0, "", false), 3, 17, 0, false)
expect(encoded).to_contain("inventory_index 3")
expect(encoded).to_contain("outcome_class \"OK\"")
expect(encoded).to_contain("passed 1")
expect(encoded).to_contain("completion_available false")
```

</details>


</details>

<details>
<summary>Advanced: preserves real assertion failures as red counts</summary>

#### preserves real assertion failures as red counts

- Serialize a failed assertion independently of passing receipts


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Serialize a failed assertion independently of passing receipts")
val encoded = collected_result_receipt(journal_outcome(0, 1, "", false), 4, 18, 1, false)
expect(encoded).to_contain("outcome_class \"ERROR\"")
expect(encoded).to_contain("passed 0")
expect(encoded).to_contain("failed 1")
expect(encoded).to_contain("observed_exit_code 1")
```

</details>


</details>

<details>
<summary>Advanced: retains timeout classification without passed progress</summary>

#### retains timeout classification without passed progress

- Serialize a deadline-expired child outcome


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Serialize a deadline-expired child outcome")
val encoded = collected_result_receipt(journal_outcome(0, 1, "TIMEOUT: after 30s", true), 5, 19, -2, true)
expect(encoded).to_contain("outcome_class \"TIMEOUT\"")
expect(encoded).to_contain("passed 0")
expect(encoded).to_contain("deadline_expired true")
expect(encoded).to_contain("timed_out true")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE.`
- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `688c20a9faedb5bcffe4700f68e3ae00326e29faae79f8f565b31083feeec6be`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `688c20a9faedb5bcffe4700f68e3ae00326e29faae79f8f565b31083feeec6be`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `688c20a9faedb5bcffe4700f68e3ae00326e29faae79f8f565b31083feeec6be`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/parallel_collected_receipts_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'records actual success counts without inventing completion proof' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl:65:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves real assertion failures as red counts' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl:73:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains timeout classification without passed progress' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/test_runner_new/parallel_collected_receipts_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/app/test_runner_new/parallel_collected_receipts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
