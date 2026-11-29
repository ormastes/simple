# adaptive_set_loop_spec

> Executable contract of `adaptive_set_for_each_observed`, the caller-owned loop

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_set_loop_spec

Executable contract of `adaptive_set_for_each_observed`, the caller-owned loop

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/collections/adaptive_set_loop_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract of `adaptive_set_for_each_observed`, the caller-owned loop
over an `AdaptiveTextSet` that visits a validated snapshot in sorted unique
order, counts the callback entries as trips and returns a completed loop
observation. It is written for the adaptive-collection maintainers who own
`src/lib/nogc_sync_mut/src/collections/adaptive_set_loop.spl` and for the
profile-capture authors who read the `loop_trip_count` metric.
Requirement: REQ-PSC-003 (measured load recorded per stable collection site).
Scenario narrative (formerly the hand-written manual):
1. Visit a set inserted in unsorted order under linear, hash and ordered
   representations; Continue visits a, b, c once and reports three trips.
2. Return Break on b; the trace ends at b and reports two trips.
3. Return an error on b; the two callback effects stay and the error is
   returned without a completed observation.
4. Visit an empty set; the callback is not invoked and zero trips are known.
5. Refuse a missing site or target identity before invoking callbacks.
6. Refuse a stored size that disagrees with the snapshot cardinality.
7. Refuse duplicate snapshot keys before callbacks.
8. Capture a completed break and a failed invocation at distinct stable sites;
   the break metric is two and the failed invocation has no loop metric.
9. Capture an empty loop and require a zero metric, distinct from absence.
10. Make capture refuse an invalid site; the completed loop and callback trace
    stay successful and the capture finish reports failure.
## Operator workflow
Run: bin/simple test test/01_unit/lib/collections/adaptive_set_loop_spec.spl
The capture scenarios open a collection capture session for the target
`native-test`, run the loop and parse the finished capture body for the
`loop_trip_count` line of each site.
## Compatibility and limitations
The API uses a validated snapshot and copies identities before callbacks.
Counts represent actual callback entries. They do not substitute for general
compiler loop instrumentation, join metrics, or cross-backend acceptance.
The capture scenarios need the collection capture externs of the runner.
## Verification guidance and troubleshooting
A wrong trip count means the loop counted a skipped key or dropped the break
entry. A completed observation after an error means failure leaked as success.
A missing or non-zero metric for the empty loop means absence and zero were
conflated. A refused capture site must never change the loop result.

## Scenarios

### caller-owned completed adaptive set loop observations

#### counts each continued body entry in sorted snapshot order

- Normalize each backing representation to its sorted unique snapshot
   - Expected: loop_test_trace equals `["a", "b", "c"]`
   - Expected: completed.site_id equals `ast-loop-source`
   - Expected: completed.target_profile_id equals `native-test`
   - Expected: completed.trips equals `3)  # oracle: three unique keys a, b, c were visited once each`
   - Expected: source.snapshot_values() equals `["a", "b", "c"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Normalize each backing representation to its sorted unique snapshot")
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    var source = AdaptiveTextSet.with_attribute(adaptive_set_default_profile(), "ast-loop-source", "native-test", attribute)
    source.insert("c")
    source.insert("a")
    source.insert("b")
    source.insert("b")
    loop_test_trace = []
    val completed = adaptive_set_for_each_observed(source, loop_continue).unwrap()
    expect(loop_test_trace).to_equal(["a", "b", "c"])
    expect(completed.site_id).to_equal("ast-loop-source")
    expect(completed.target_profile_id).to_equal("native-test")
    expect(completed.trips).to_equal(3)  # oracle: three unique keys a, b, c were visited once each
    expect(source.snapshot_values()).to_equal(["a", "b", "c"])
```

</details>

#### counts the break entry and does not visit later keys

- Count the callback entry that returns Break
   - Expected: loop_test_trace equals `["a", "b"]`
   - Expected: completed.trips equals `2)  # oracle: the callback was entered for a and b, and b returned Break`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Count the callback entry that returns Break")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop-break", "native-test")
source.insert("a")
source.insert("b")
source.insert("c")
loop_test_trace = []
val completed = adaptive_set_for_each_observed(source, loop_break_on_b).unwrap()
expect(loop_test_trace).to_equal(["a", "b"])
expect(completed.trips).to_equal(2)  # oracle: the callback was entered for a and b, and b returned Break
```

</details>

#### returns no completed observation after callback failure

- Propagate callback error without reporting completion
   - Expected: loop_test_trace equals `["a", "b"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Propagate callback error without reporting completion")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop-error", "native-test")
source.insert("a")
source.insert("b")
source.insert("c")
loop_test_trace = []
val failed = adaptive_set_for_each_observed(source, loop_fail_on_b)
expect(loop_test_trace).to_equal(["a", "b"])
expect(failed.is_err()).to_be(true)
match failed:
    case Err(reason): expect(reason).to_equal("loop callback failed at b")
    case Ok(_): assert(false)
```

</details>

#### returns a known zero-trip observation for empty input

- Return a measured zero without invoking the callback
   - Expected: loop_test_trace equals `[]`
   - Expected: completed.site_id equals `ast-loop-empty`
   - Expected: completed.target_profile_id equals `native-test`
   - Expected: completed.trips equals `0)  # oracle: an empty set enters the callback zero times`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Return a measured zero without invoking the callback")
val source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop-empty", "native-test")
loop_test_trace = []
val completed = adaptive_set_for_each_observed(source, loop_fail_if_called).unwrap()
expect(loop_test_trace).to_equal([])
expect(completed.site_id).to_equal("ast-loop-empty")
expect(completed.target_profile_id).to_equal("native-test")
expect(completed.trips).to_equal(0)  # oracle: an empty set enters the callback zero times
```

</details>

#### requires source site and target identities before invoking the body

- Reject missing identity before any callback entry
   - Expected: loop_test_trace equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Reject missing identity before any callback entry")
val no_site = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "", "native-test")
val no_target = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop", "")
loop_test_trace = []
expect(adaptive_set_for_each_observed(no_site, loop_continue).is_err()).to_be(true)
expect(adaptive_set_for_each_observed(no_target, loop_continue).is_err()).to_be(true)
expect(loop_test_trace).to_equal([])
```

</details>

#### rejects incomplete snapshots before invoking the body

- Reject size and snapshot disagreement before callbacks
   - Expected: loop_test_trace equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Reject size and snapshot disagreement before callbacks")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop-incomplete", "native-test")
source.insert("a")
source.size = 2
loop_test_trace = []
expect(adaptive_set_for_each_observed(source, loop_continue).is_err()).to_be(true)
expect(loop_test_trace).to_equal([])
```

</details>

#### rejects duplicate snapshots before invoking the body

- Reject duplicate physical keys before callbacks
   - Expected: loop_test_trace equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Reject duplicate physical keys before callbacks")
var duplicate = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-loop-duplicate", "native-test")
duplicate.linear_values = ["a", "a"]
duplicate.size = 2
loop_test_trace = []
expect(adaptive_set_for_each_observed(duplicate, loop_continue).is_err()).to_be(true)
expect(loop_test_trace).to_equal([])
```

</details>

#### captures a completed two-trip break and omits a callback error

- Serialize a completed break and keep failed invocation absent
   - Expected: completed.trips equals `2)  # oracle: the callback was entered for a and b, and b returned Break`
   - Expected: captured_loop_trip_count(body, break_site) equals `2)  # oracle: the captured loop_trip_count of the break site equals its two e... (full value in folded executable source)`
   - Expected: captured_loop_trip_count(body, error_site) equals `-1)  # oracle: -1 is the helper's sentinel for a site with no loop_trip_count... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Serialize a completed break and keep failed invocation absent")
val target = "native-test"
val break_site = "ast://unit/adaptive-set-loop/break#stable"
val error_site = "ast://unit/adaptive-set-loop/error#stable"
expect(collection_capture_begin(target)).to_be(true)
var breaking = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), break_site, target)
breaking.insert("a")
breaking.insert("b")
breaking.insert("c")
loop_test_trace = []
val completed = adaptive_set_for_each_observed(breaking, loop_break_on_b).unwrap()
expect(completed.trips).to_equal(2)  # oracle: the callback was entered for a and b, and b returned Break

var failing = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), error_site, target)
failing.insert("a")
failing.insert("b")
loop_test_trace = []
expect(adaptive_set_for_each_observed(failing, loop_fail_on_b).is_err()).to_be(true)

val body = collection_capture_finish() ?? ""
expect(captured_loop_trip_count(body, break_site)).to_equal(2)  # oracle: the captured loop_trip_count of the break site equals its two entries
expect(captured_loop_trip_count(body, error_site)).to_equal(-1)  # oracle: -1 is the helper's sentinel for a site with no loop_trip_count line (failed loop)
```

</details>

<details>
<summary>Advanced: captures an empty loop as a known zero-trip observation</summary>

#### captures an empty loop as a known zero-trip observation

- Distinguish completed zero from an absent loop measurement
   - Expected: completed.trips equals `0)  # oracle: an empty set enters the callback zero times`
   - Expected: loop_test_trace equals `[]`
   - Expected: captured_loop_trip_count(body, site) equals `0)  # oracle: a completed empty loop captures a known zero, distinct from the... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Distinguish completed zero from an absent loop measurement")
val target = "native-test"
val site = "ast://unit/adaptive-set-loop/empty#stable"
expect(collection_capture_begin(target)).to_be(true)
val source = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), site, target)
loop_test_trace = []
val completed = adaptive_set_for_each_observed(source, loop_fail_if_called).unwrap()
expect(completed.trips).to_equal(0)  # oracle: an empty set enters the callback zero times
expect(loop_test_trace).to_equal([])
val body = collection_capture_finish() ?? ""
expect(captured_loop_trip_count(body, site)).to_equal(0)  # oracle: a completed empty loop captures a known zero, distinct from the -1 absent sentinel
```

</details>


</details>

<details>
<summary>Advanced: keeps the completed loop result when capture rejects its site</summary>

#### keeps the completed loop result when capture rejects its site

- Report capture failure at finish without changing loop semantics
   - Expected: completed.trips equals `1)  # oracle: the single inserted key a entered the callback once`
   - Expected: loop_test_trace equals `["a"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Report capture failure at finish without changing loop semantics")
val target = "native-test"
expect(collection_capture_begin(target)).to_be(true)
var source = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), "not-an-admitted-site", target)
source.insert("a")
loop_test_trace = []
val completed = adaptive_set_for_each_observed(source, loop_continue).unwrap()
expect(completed.trips).to_equal(1)  # oracle: the single inserted key a entered the callback once
expect(loop_test_trace).to_equal(["a"])
expect(collection_capture_finish()).to_be_nil()
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ad420d7910f276ca0d0316f8e0a9aa351263aab85a56c693d553f452882beb75`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ad420d7910f276ca0d0316f8e0a9aa351263aab85a56c693d553f452882beb75`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ad420d7910f276ca0d0316f8e0a9aa351263aab85a56c693d553f452882beb75`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/collections/adaptive_set_loop_spec.spl
mirror: doc/06_spec/01_unit/lib/collections/adaptive_set_loop_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=55 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/collections/adaptive_set_loop_spec.spl:83:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'counts each continued body entry in sorted snapshot order' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_set_loop_spec.spl:100:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'counts the break entry and does not visit later keys' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_set_loop_spec.spl:112:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns no completed observation after callback failure' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/collections/adaptive_set_loop_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/lib/collections/adaptive_set_loop_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
