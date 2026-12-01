# reporting_closeout_spec

> Test-runner maintainers verify actual human summary rendering and the reason

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# reporting_closeout_spec

Test-runner maintainers verify actual human summary rendering and the reason

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/test_runner/reporting_closeout_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Test-runner maintainers verify actual human summary rendering and the reason
propagated when parallel result collection stops further admission.

## Scope
Four scenarios render eight summary shapes and exercise completed-child receipt
failure, timed-out-child receipt failure, and the reserved cleanup diagnostic.

## Assumptions and preconditions
Run from the pinned repository root. SIMPLE_BINARY and SIMPLE_TEST_BINARY must
name the same reviewed source-capable runtime; SIMPLE_PROJECT_ROOT names this
source tree. The private tmp receipt directory must be writable. An exclusive
request marker confines the deliberate result-path collision to this test.

## Primary workflow
Render the actual summary function for skipped, mixed, passing, carried-pass,
failing, pending and empty outcomes. Run the actual parallel owner with one
worker and a pending sibling; require that completed and timed-out receipt
failures retain their receipt prefix and detail. Then exercise the actual
reserved cleanup parser and require its distinct diagnostic to remain intact.

## Unsupported behavior and limitations
The cleanup control is a protocol fixture, not evidence of a native-cache defect.
This spec does not build or qualify a native CLI, branch/MC/DC coverage,
whole-suite behavior, QEMU, or a release. Receipt collisions create a directory
at the owned result path; they never delete another invocation's evidence.

## Verification
Require four executed cases, four passes, zero debt, and an exact selected-file
canonical verdict. The admitted --assert-ran route requires fresh structured
child evidence before classification. Aggregate stdout suppresses individual
scenario rows; that limitation and the unretained final raw receipt are preserved
in the independent review. No passing runtime scenario is replayed for metadata.

## Recovery and troubleshooting
On failure retain the invocation manifest, bounded captures, and result-path
collision. Check the first error prefix and actual timed_out flag. A setup or
producer mismatch remains a failed diagnostic; do not relabel it as a pass.
The root-admitted P1 --no-cover-check run supplies behavioral evidence only.

## Lifecycle evidence
Research (doc/01_research/) and architecture (doc/04_architecture/): N/A; this is
a narrow correction within existing summary and collection owners. Standalone
plan (doc/03_plan/) and design (doc/05_design/): N/A; the reviewed fixture and
controller plan is build/verify/windows-whole-tests-20261130/astra-followup/reporting-review.md.
Behavioral evidence and limitations are tracked in
doc/08_tracking/bug/test_runner_reporting_closeout_2026_12_01.md.

## Scenarios

### reporting closeout honesty

#### renders body and mixed all-skips neutrally and preserves verdict priorities

- Render the actual print_summary function for eight outcome shapes
   - Expected: section does not contain `All tests passed!`
   - Expected: reporting_section(out, "carried") does not contain `No tests passed:`
   - Expected: reporting_section(out, "failed") does not contain `No tests passed:`
   - Expected: reporting_section(out, "pending") does not contain `No tests passed:`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Render the actual print_summary function for eight outcome shapes")
val out = reporting_run("summary_probe")
for label in ["body", "mixed"]:
    val section = reporting_section(out, label)
    expect(section).to_contain("neutral=true")
    expect(section).to_contain("No tests passed: all ")
    expect(section.contains("All tests passed!")).to_equal(false)
expect(reporting_section(out, "feature")).to_contain("No tests ran: 1 file(s) gated")
expect(reporting_section(out, "passing")).to_contain("All tests passed!")
expect(reporting_section(out, "carried")).to_contain("All tests passed!")
expect(reporting_section(out, "carried").contains("No tests passed:")).to_equal(false)
expect(reporting_section(out, "failed")).to_contain("Some tests failed.")
expect(reporting_section(out, "failed").contains("No tests passed:")).to_equal(false)
expect(reporting_section(out, "pending").contains("No tests passed:")).to_equal(false)
expect(reporting_section(out, "empty")).to_contain("No tests selected.")
```

</details>

#### propagates completed-child receipt persistence refusal to pending siblings

- Collide the owned result receipt path before normal collection


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Collide the owned result receipt path before normal collection")
expect(reporting_run("reporting_probe", "receipt")).to_contain("REPORTING-CLOSEOUT-PASS receipt")
```

</details>

#### propagates timed-out-child receipt persistence refusal to pending siblings

- Collide the receipt path then let the normal thirty-second child deadline expire


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Collide the receipt path then let the normal thirty-second child deadline expire")
expect(reporting_run("reporting_probe", "timeout")).to_contain("REPORTING-CLOSEOUT-PASS timeout")
```

</details>

#### preserves the real reserved cleanup diagnostic and its pending-sibling reason

- Exercise the actual child parser with its reserved cleanup diagnostic


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Exercise the actual child parser with its reserved cleanup diagnostic")
expect(reporting_run("reporting_probe", "cleanup")).to_contain("REPORTING-CLOSEOUT-PASS cleanup")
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

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4c07e0debc74382727902ba7d529468f93bb22dd00accb0e6d0f7cbbdb8a4b83`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4c07e0debc74382727902ba7d529468f93bb22dd00accb0e6d0f7cbbdb8a4b83`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4c07e0debc74382727902ba7d529468f93bb22dd00accb0e6d0f7cbbdb8a4b83`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 02_integration/app/test_runner/reporting_closeout_spec.spl
mirror: doc/06_spec/02_integration/app/test_runner/reporting_closeout_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=80 maintainability=85
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/app/test_runner/reporting_closeout_spec.spl:1:1: advice SSDOC-COV-001 [coverage] (-20): the authored requirement defines adverse behavior but no adverse scenario is named
  why: Specifications should explain behavior outside the happy path.
  improve: Add adverse-path scenarios required by the source, or record a reasoned suppression.
02_integration/app/test_runner/reporting_closeout_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/app/test_runner/reporting_closeout_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'renders body and mixed all-skips neutrally and preserves verdict priorities' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/app/test_runner/reporting_closeout_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'propagates completed-child receipt persistence refusal to pending siblings' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/app/test_runner/reporting_closeout_spec.spl:101:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'propagates timed-out-child receipt persistence refusal to pending siblings' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
