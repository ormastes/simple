# IoDriver bounded timer polling

> Runtime maintainers verify timer-only fallback waiting, caller budgets and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# IoDriver bounded timer polling

Runtime maintainers verify timer-only fallback waiting, caller budgets and

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Runtime maintainers verify timer-only fallback waiting, caller budgets and
fresh deadline observations without fabricating native backend readiness.

## Assumptions and preconditions

Run from the repository root with SIMPLE_BINARY selecting the compiler and
SIMPLE_LIB its source tree. A writable temporary directory and the existing
host sleep/clock facade are required. No network descriptors or devices are
needed for the portable timer-only path.

## Traceability and operator workflow

REQ-SSPEC-UNIT covers deterministic wait boundaries, queue retention and the
original failed timeout example. Run `simple test test/01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Verification and evidence

The private budget helper receives exact clock values in canonical same-file
owner context. Test overdue/exact deadlines, elapsed caller budget, zero and
negative timeouts. Real queue checks preserve a future timer when polling is
nonblocking or max_count is zero. The actual 100 ms source example must
complete its operation and not deliver it twice. Child sentinels ensure that
each positive program reached its final oracle.

## Unsupported behavior and limitations

These cases do not claim a native epoll/IOCP event wait, network readiness,
hardware qualification, exact microsecond scheduling, or MC/DC probe coverage.
The portable poll wait blocks the host thread; it is not async suspension.

## Troubleshooting and generation history

An empty timeout result must not be made green by removing the completion
assertion. Inspect the retained child diagnostics and timer owner state.
Authored on 2026-11-30 for async_io_timer_poll_wait_and_clock_refresh_2026_11_30;
the two already-passing capability model cases are retained separately.

## Scenarios

### IoDriver bounded timer polling

#### bounds waits by exact deadlines and remaining caller budgets

- Evaluate deterministic timer wait boundaries in the real owner


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Evaluate deterministic timer wait boundaries in the real owner")
val code = "expect(io_timer_wait_budget_ms_v1(1000, 1101, 1100, 200)).to_equal(0)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1100, 1100, 200)).to_equal(0)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1000, 1100, 50)).to_equal(50)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1020, 1100, 50)).to_equal(30)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1050, 1100, 50)).to_equal(0)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1000, 1100, 0)).to_equal(0)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1020, 1100, -1)).to_equal(80)\n" +
    "expect(io_timer_wait_budget_ms_v1(1000, 1000, 1030, 50)).to_equal(30)\n"
verify_driver_timer_program("budget", code)
```

</details>

#### retains a future timer under zero timeout and zero completion capacity

- Poll a real future timer without consuming or waiting for it


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Poll a real future timer without consuming or waiting for it")
val code = "val driver = IoDriver.new()\nval op = driver.submit_timeout(60000)\n" +
    "expect(op).to_be_greater_than(0)\nexpect(driver.poll_count(8, 0)).to_equal(0)\n" +
    "expect(driver.flush()).to_equal(1)\nexpect(driver.poll_count(0, 60000)).to_equal(0)\n" +
    "expect(driver.flush()).to_equal(1)\ndriver.close()\nexpect(driver.flush()).to_equal(0)\n"
verify_driver_timer_program("pending", code)
```

</details>

#### completes the actual timeout source example once

- Select the original failed driver example without changing its operation
- Verify its real completion and one-shot delivery before closing


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Select the original failed driver example without changing its operation")
val owner = driver_timer_owner_source()
val sections = owner.split("```simple\n")
expect(sections.len()).to_be_greater_than(1)
val example = sections[1].split("```")[0]
expect(example).to_contain("driver.submit_timeout(100)")
expect(example).to_contain("driver.close()")
val verified = example.replace("driver.close()", "expect(completions.len()).to_be_greater_than(0)\nexpect(completions[0].id).to_equal(op)\nexpect(driver.poll_count(64, 0)).to_equal(0)\ndriver.close()")
step("Verify its real completion and one-shot delivery before closing")
verify_driver_timer_program("source-example", verified)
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

- Canonical SPipe generation for source `ef1c662d4f1c148d9896ad8b0703bb95054aaf0d86c862fab8082ff4b8fb3bce`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ef1c662d4f1c148d9896ad8b0703bb95054aaf0d86c862fab8082ff4b8fb3bce`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ef1c662d4f1c148d9896ad8b0703bb95054aaf0d86c862fab8082ff4b8fb3bce`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **89/100**; effective score: **89/100**; blockers: **0**.

SSpec documentization score: 89/100
source: 01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=80 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:1:1: advice SSDOC-COV-001 [coverage] (-20): the authored requirement defines adverse behavior but no adverse scenario is named
  why: Specifications should explain behavior outside the happy path.
  improve: Add adverse-path scenarios required by the source, or record a reasoned suppression.
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:72:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'bounds waits by exact deadlines and remaining caller budgets' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:85:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains a future timer under zero timeout and zero completion capacity' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.spl:94:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'completes the actual timeout source example once' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_async_mut/io/driver_timer_wait_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
