# Observer profile fold: how raw Entry/Exit edges become a per-function profile

> Profile mode is not a second instrumentation path. It folds the same raw-edge

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Observer profile fold: how raw Entry/Exit edges become a per-function profile

Profile mode is not a second instrumentation path. It folds the same raw-edge

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/common/trace/observer_profile_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Profile mode is not a second instrumentation path. It folds the same raw-edge
stream that log mode prints, using one stack per context, and it never guesses:
an Exit with no open Entry is counted as `unmatched_exits`, and an Entry that
never closes is counted as `open_entries`. This spec is the reference for the
fold's arithmetic and for each of those disclosure rules.

Audience: anyone reading a profile and asking whether a number can be trusted.
Every scenario below states the edge stream it feeds in and the exact numbers
the fold must report; times are in the stream's own units (nanoseconds).

## Scenarios

### fold of well-formed streams

#### charges a callee's time to the caller's inclusive but not exclusive time

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-XRAY-V1-API-01
# outer 100..300 calls inner 150..170: outer owns 200 total, 180 of it its own.
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 100u64), enter(2u32, 1u64, 150u64),
    leave(2u32, 1u64, 170u64), leave(1u32, 1u64, 300u64)])
expect(totals(profile)).to_equal("events=4 unmatched=0 open=0")
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=200 excl=180 depth=1")
expect(row_text(profile, 2u32)).to_equal("calls=1 incl=20 excl=20 depth=2")
```

</details>

#### treats a tail exit exactly like an exit

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 10u64),
    edge(TraceEventKindV1.TailExit, 1u32, 1u64, 40u64)])
expect(totals(profile)).to_equal("events=2 unmatched=0 open=0")
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=30 excl=30 depth=1")
```

</details>

#### counts events of other kinds but folds nothing from them

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([edge(TraceEventKindV1.Loss, 0u32, 1u64, 5u64),
    edge(TraceEventKindV1.PairedSpan, 1u32, 1u64, 6u64)])
expect(totals(profile)).to_equal("events=2 unmatched=0 open=0")
expect(profile.functions.len()).to_equal(0)
```

</details>

#### tracks recursion depth and keeps the deepest level seen

- f calls f calls f, then a later shallow call must not lower the depth
   - Expected: totals(profile) equals `events=8 unmatched=0 open=0`
   - Expected: row_text(profile, 1u32) equals `calls=4 incl=100 excl=60 depth=3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("f calls f calls f, then a later shallow call must not lower the depth")
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), enter(1u32, 1u64, 10u64),
    enter(1u32, 1u64, 20u64), leave(1u32, 1u64, 30u64), leave(1u32, 1u64, 40u64),
    leave(1u32, 1u64, 50u64), enter(1u32, 1u64, 60u64), leave(1u32, 1u64, 70u64)])
expect(totals(profile)).to_equal("events=8 unmatched=0 open=0")
expect(row_text(profile, 1u32)).to_equal("calls=4 incl=100 excl=60 depth=3")
```

</details>

#### keeps one stack per context so interleaved threads do not mix

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), enter(2u32, 2u64, 5u64),
    leave(1u32, 1u64, 10u64), leave(2u32, 2u64, 25u64)])
expect(totals(profile)).to_equal("events=4 unmatched=0 open=0")
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=10 excl=10 depth=1")
expect(row_text(profile, 2u32)).to_equal("calls=1 incl=20 excl=20 depth=1")
```

</details>

### fold of damaged streams discloses instead of guessing

#### counts an exit that has no entry as unmatched and records no function

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([leave(7u32, 1u64, 10u64)])
expect(totals(profile)).to_equal("events=1 unmatched=1 open=0")
expect(row_text(profile, 7u32)).to_equal("absent")
```

</details>

#### does not pair an exit with an entry of another context

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), leave(1u32, 2u64, 10u64)])
expect(totals(profile)).to_equal("events=2 unmatched=1 open=1")
expect(row_text(profile, 1u32)).to_equal("calls=0 incl=0 excl=0 depth=1")
```

</details>

#### counts an entry that never exits as open

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), enter(2u32, 1u64, 10u64),
    leave(2u32, 1u64, 20u64)])
expect(totals(profile)).to_equal("events=3 unmatched=0 open=1")
expect(row_text(profile, 1u32)).to_equal("calls=0 incl=0 excl=0 depth=1")
```

</details>

#### closes the outer frame and counts the frames it abandoned as open

- outer exits while inner is still open: inner is dropped from the stack, not charged
   - Expected: totals(profile) equals `events=3 unmatched=0 open=1`
   - Expected: row_text(profile, 1u32) equals `calls=1 incl=50 excl=50 depth=1`
   - Expected: row_text(profile, 2u32) equals `calls=0 incl=0 excl=0 depth=2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("outer exits while inner is still open: inner is dropped from the stack, not charged")
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), enter(2u32, 1u64, 10u64),
    leave(1u32, 1u64, 50u64)])
expect(totals(profile)).to_equal("events=3 unmatched=0 open=1")
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=50 excl=50 depth=1")
expect(row_text(profile, 2u32)).to_equal("calls=0 incl=0 excl=0 depth=2")
```

</details>

#### keeps another context's open frames when one context abandons its own

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 0u64), enter(3u32, 2u64, 5u64),
    enter(2u32, 1u64, 10u64), leave(1u32, 1u64, 50u64), leave(3u32, 2u64, 60u64)])
expect(totals(profile)).to_equal("events=5 unmatched=0 open=1")
expect(row_text(profile, 3u32)).to_equal("calls=1 incl=55 excl=55 depth=1")
```

</details>

#### clamps a backwards clock to zero rather than wrapping the unsigned time

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 100u64), leave(1u32, 1u64, 50u64)])
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=0 excl=0 depth=1")
```

</details>

#### clamps exclusive time to zero when a child outlasts its parent

- child measured 90, parent closes with only 50 on its own clock
   - Expected: row_text(profile, 1u32) equals `calls=1 incl=50 excl=0 depth=1`
   - Expected: row_text(profile, 2u32) equals `calls=1 incl=90 excl=90 depth=2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("child measured 90, parent closes with only 50 on its own clock")
val profile = trace_profile_fold_v1([enter(1u32, 1u64, 100u64), enter(2u32, 1u64, 110u64),
    leave(2u32, 1u64, 200u64), leave(1u32, 1u64, 150u64)])
expect(row_text(profile, 1u32)).to_equal("calls=1 incl=50 excl=0 depth=1")
expect(row_text(profile, 2u32)).to_equal("calls=1 incl=90 excl=90 depth=2")
```

</details>

### profile lookup

#### finds a folded function by id and reports None for an unseen one

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val profile = trace_profile_fold_v1([enter(4u32, 1u64, 0u64), leave(4u32, 1u64, 8u64)])
expect(trace_profile_function_v1(profile, 4u32).is_some()).to_equal(true)
expect(trace_profile_function_v1(profile, 5u32).is_none()).to_equal(true)
```

</details>

#### folds an empty stream to an empty profile

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(totals(trace_profile_fold_v1([]))).to_equal("events=0 unmatched=0 open=0")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-XRAY-V1-API-01`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `b2fa61b3851eab865b379fc082d1bb942fd401a524fa1ddee6c694cc2d7a3afe`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `b2fa61b3851eab865b379fc082d1bb942fd401a524fa1ddee6c694cc2d7a3afe`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `b2fa61b3851eab865b379fc082d1bb942fd401a524fa1ddee6c694cc2d7a3afe`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **82/100**; effective score: **82/100**; blockers: **0**.

SSpec documentization score: 82/100
source: 01_unit/lib/common/trace/observer_profile_v1_spec.spl
mirror: doc/06_spec/01_unit/lib/common/trace/observer_profile_v1_spec.md (current)
findings: 12 blockers: 0
  narrative=100 structure=60 oracle=90
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/common/trace/observer_profile_v1_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:45:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'charges a callee's time to the caller's inclusive but not exclusive time' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:54:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'treats a tail exit exactly like an exit' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:60:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'counts events of other kinds but folds nothing from them' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'tracks recursion depth and keeps the deepest level seen' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:74:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps one stack per context so interleaved threads do not mix' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:98:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'closes the outer frame and counts the frames it abandoned as open' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/trace/observer_profile_v1_spec.spl:116:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'clamps exclusive time to zero when a child outlasts its parent' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/common/trace/observer_profile_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/common/trace/observer_profile_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
