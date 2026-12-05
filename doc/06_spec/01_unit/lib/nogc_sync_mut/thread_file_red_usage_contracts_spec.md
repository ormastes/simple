# Thread and File failing Usage contracts

> Library maintainers verify only the three previously failing Usage blocks.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Thread and File failing Usage contracts

Library maintainers verify only the three previously failing Usage blocks.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Library maintainers verify only the three previously failing Usage blocks.
REQ-SSPEC-UNIT covers optional thread results and portable file fixtures.

## Assumptions and preconditions

Run from the repository root with SIMPLE_BINARY and SIMPLE_LIB selecting
the admitted Windows interpreter. build/test-artifacts and TEMP must be writable.
Other three thread and two file examples already passed and are not replayed.

## Verification and evidence

Each child executes the complete actual owner followed by the extracted
source example, then value assertions and a sentinel. Child programs live
under this checkout to preserve source binding. The parent retains failures.
Thread workers capture no mutable state; the parent owns and consumes both
handles, checks returned values, then verifies repeat joins yield None.
File examples retain real write/read/existence/delete and seek oracles.

## Unsupported behavior and limitations

Baseline seek early-return was not reproduced during owned diagnosis;
portable setup is validated without claiming a seek implementation repair.
No runtime ABI, native provider, hardware, or MC/DC qualification is implied.

## Troubleshooting and operator workflow

Run `simple test test/01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Inspect child diagnostics for failed calls; do not drop existence checks or
replace real File operations with synthetic fixtures. Generate the manual
with sspec-maintain documentize and deny blocker findings once.

## Traceability and history

Authored 2026-11-30 for thread_parallel_usage_optional_join_2026_11_30 and
file_usage_portable_temp_paths_2026_11_30. Existing green cohorts are preserved.

## Scenarios

### Thread and File failing Usage contracts

#### unwraps parallel results and rejects repeat consumption

- Execute only the failed parallel computation and verify owned results


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Execute only the failed parallel computation and verify owned results")
val oracles = "expect(r1).to_equal(100)\nexpect(r2).to_equal(100)\nexpect(r1 + r2).to_equal(200)\n" +
    "expect(h1.join().is_none()).to_equal(true)\nexpect(h2.join().is_none()).to_equal(true)\n"
verify_thread_file_red_usage("src/lib/nogc_sync_mut/concurrent/thread.spl", 2, true, "parallel", oracles)
```

</details>

#### checks real file existence and deletion in isolated portable storage

- Execute only the failed static convenience block with real File methods


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Execute only the failed static convenience block with real File methods")
val oracles = "expect(text).to_equal(\"hello from File\")\nexpect(File.exists(path)).to_equal(false)\n"
verify_thread_file_red_usage("src/lib/nogc_sync_mut/io/file.spl", 2, false, "static", oracles)
```

</details>

#### rewinds and reads the actual portable seek example

- Execute only the baseline failed seek block and verify content and closure


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Execute only the baseline failed seek block and verify content and closure")
val oracles = "expect(content).to_equal(\"abcdef\")\nexpect(fh.is_open()).to_equal(false)\n"
verify_thread_file_red_usage("src/lib/nogc_sync_mut/io/file.spl", 3, false, "seek", oracles)
```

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

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7e0afb0dc0043270990fcb466a769a863ee02345b830a5ea25a932338c2ea57b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7e0afb0dc0043270990fcb466a769a863ee02345b830a5ea25a932338c2ea57b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7e0afb0dc0043270990fcb466a769a863ee02345b830a5ea25a932338c2ea57b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl:69:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'unwraps parallel results and rejects repeat consumption' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl:76:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'checks real file existence and deletion in isolated portable storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.spl:82:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rewinds and reads the actual portable seek example' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_sync_mut/thread_file_red_usage_contracts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
