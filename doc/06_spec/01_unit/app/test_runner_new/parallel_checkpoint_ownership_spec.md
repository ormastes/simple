# parallel_checkpoint_ownership_spec

> Test-runner maintainers verify invocation-owned parallel progress using actual

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# parallel_checkpoint_ownership_spec

Test-runner maintainers verify invocation-owned parallel progress using actual

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Test-runner maintainers verify invocation-owned parallel progress using actual
exclusive file creation, durable writes, reads, and selective retirement.

## Scope
These four component scenarios cover independent owner progress, preservation
of another active request, owner/receipt collision refusal, and malformed tokens.

## Assumptions and preconditions
Run from the pinned repository root with a source-capable P1 interpreter and a
writable private tmp directory. Unique PID/timestamp owners isolate these files.
No shared checkpoint or foreign receipt may be removed to make a test pass.

## Primary workflow
Claim two independent owners, persist their progress and receipts, retire one,
and compare the other owner's exact bytes. Then exercise existing-owner and
foreign-receipt refusal, followed by invalid owner-token refusals. The folded
scenario bodies are the authoritative ordered operations; no helper step is
added solely to change documentation scoring.

## Unsupported behavior and limitations
Progress is evidence while QEMU is pending, never authenticated resume credit.
This component spec does not establish native, QEMU, whole-suite, or release
qualification. Separate source CLI controls cover legacy parallel refusal,
authentic sequential resume, and actual simultaneous invocation ownership.

## Verification
Require four executed examples, four passes, and no skipped or blocked examples.
The existing passing runtime evidence is retained after comment/docstring-only
metadata updates; executable-body equivalence is recorded before regeneration.
CLI refusal and sequential-compatibility evidence remain separately reconciled.

## Recovery and troubleshooting
On an ownership or byte mismatch, retain both owners' paths and receipts and
inspect the first failing assertion. Do not delete another invocation's files.
A foreign receipt intentionally left by a failing test is diagnostic evidence.
A source or producer mismatch requires a new reviewed pin, not a silent replay.

## Lifecycle evidence
Research (doc/01_research/) and architecture (doc/04_architecture/): N/A; this is
a narrow correction to the existing checkpoint ownership contract. Standalone
plan (doc/03_plan/) and design (doc/05_design/): N/A; the reviewed bounded plan
is build/verify/windows-whole-tests-20261130/astra-followup/checkpoint-concurrent-ownership-plan.md.

## Scenarios

### Parallel checkpoint ownership

<details>
<summary>Advanced: retains both active requests and retires only its own completed progress</summary>

#### retains both active requests and retires only its own completed progress

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
val owner_a = checkpoint_test_owner()
# Distinct valid invocation identities even on a coarse host clock.
val owner_b = "{getpid()}-{time_now_unix_micros() + 1}"
expect(checkpoint_owned_claim(owner_a)).to_equal(true)
expect(checkpoint_owned_claim(owner_b)).to_equal(true)
expect(checkpoint_owned_save(owner_a, ["a_spec.spl"], 1, 0, 0, "parallel-normal-complete")).to_equal(true)
expect(checkpoint_owned_save(owner_b, ["b_spec.spl"], 0, 1, 0, "parallel-normal-complete")).to_equal(true)
expect(checkpoint_owned_receipts_save(owner_a, "a terminal\n")).to_equal(true)
expect(checkpoint_owned_receipts_save(owner_b, "b terminal\n")).to_equal(true)
val b_checkpoint = file_read(checkpoint_owned_path(owner_b))
val b_receipts = file_read(checkpoint_owned_receipts_path(owner_b))
expect(checkpoint_owned_retire(owner_a)).to_equal(true)
expect(file_exists(checkpoint_owned_path(owner_a))).to_equal(false)
expect(file_exists(checkpoint_owned_receipts_path(owner_a))).to_equal(false)
expect(file_read(checkpoint_owned_path(owner_b))).to_equal(b_checkpoint)
expect(file_read(checkpoint_owned_receipts_path(owner_b))).to_equal(b_receipts)
expect(checkpoint_owned_retire(owner_b)).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: refuses an existing owner collision without changing its progress</summary>

#### refuses an existing owner collision without changing its progress

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
val owner = checkpoint_test_owner()
expect(checkpoint_owned_claim(owner)).to_equal(true)
expect(checkpoint_owned_save(owner, ["keep_spec.spl"], 3, 0, 0, "parallel-normal-complete")).to_equal(true)
val before = file_read(checkpoint_owned_path(owner))
expect(checkpoint_owned_claim(owner)).to_equal(false)
expect(file_read(checkpoint_owned_path(owner))).to_equal(before)
expect(checkpoint_owned_retire(owner)).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: refuses foreign receipt collisions and never deletes foreign evidence</summary>

#### refuses foreign receipt collisions and never deletes foreign evidence

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
val owner = checkpoint_test_owner()
val path = checkpoint_owned_receipts_path(owner)
dir_create_all("tmp")
file_write(path, "foreign receipt")
expect(checkpoint_owned_claim(owner)).to_equal(false)
expect(checkpoint_owned_retire(owner)).to_equal(false)
expect(file_read(path)).to_equal("foreign receipt")
file_delete(path)
```

</details>


</details>

<details>
<summary>Advanced: rejects malformed owner tokens without touching any file</summary>

#### rejects malformed owner tokens without touching any file

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(checkpoint_owned_path("../other")).to_equal("")
expect(checkpoint_owned_path("-2")).to_equal("")
expect(checkpoint_owned_path("1-")).to_equal("")
expect(checkpoint_owned_path("x-2")).to_equal("")
expect(checkpoint_owned_path("1-2x")).to_equal("")
expect(checkpoint_owned_path("1-?")).to_equal("")
expect(checkpoint_owned_path("1-12345678901234567890")).to_equal("")
expect(checkpoint_owned_path("1-9223372036854775808")).to_equal("")
expect(checkpoint_owned_path("1-0")).to_equal("")
expect(checkpoint_owned_path("01-2")).to_equal("")
expect(checkpoint_owned_claim("../other")).to_equal(false)
expect(checkpoint_owned_save("../other", [], 1, 0, 0, "parallel-normal-complete")).to_equal(false)
expect(checkpoint_owned_retire("../other")).to_equal(false)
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

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9a4c12beff37b61694634d2a281fc7fb07e39384e869145361ed822980bb3988`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9a4c12beff37b61694634d2a281fc7fb07e39384e869145361ed822980bb3988`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9a4c12beff37b61694634d2a281fc7fb07e39384e869145361ed822980bb3988`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **94/100**; effective score: **94/100**; blockers: **0**.

SSpec documentization score: 94/100
source: 01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=60 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl:65:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'retains both active requests and retires only its own completed progress' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl:85:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'refuses an existing owner collision without changing its progress' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl:95:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'refuses foreign receipt collisions and never deletes foreign evidence' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl:106:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'rejects malformed owner tokens without touching any file' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
