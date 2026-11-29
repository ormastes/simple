# adaptive_set_filter_spec

> Executable contract of `adaptive_set_filter_observed`, the caller-owned filter

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_set_filter_spec

Executable contract of `adaptive_set_filter_observed`, the caller-owned filter

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/collections/adaptive_set_filter_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract of `adaptive_set_filter_observed`, the caller-owned filter
over an `AdaptiveTextSet` that returns a fresh unique result set together with a
completed selectivity observation (evaluated and accepted counts). It is written
for the adaptive-collection maintainers who own
`src/lib/nogc_sync_mut/src/collections/adaptive_set_filter.spl` and for the
profile-feedback authors who consume its observation.
Requirement: REQ-PSC-003 (measured load recorded per stable collection site).
## Operator workflow
Run: bin/simple test test/01_unit/lib/collections/adaptive_set_filter_spec.spl
Each scenario builds a small text set with a site id and target profile id,
runs one predicate through the filter and inspects the returned result, the
observation and the unchanged source.
## Compatibility and limitations
The scenarios cover all three representations (linear, hash, ordered) for the
happy path only; error paths use the default representation. The incomplete
snapshot scenario models the observable invariant after a dropped backing push;
it is not allocator fault-injection evidence. Predicate callbacks are plain
functions counting calls through a module variable.
## Verification guidance and troubleshooting
A failing count means the filter evaluated a key it should not have, or skipped
one. A failing error scenario means a partial result or a completed observation
escaped after a predicate failure, or a malformed snapshot reached the predicate.
A failing independence scenario means the result shares storage with the source.

## Scenarios

### caller-owned completed adaptive set filter observations

#### returns the actual unique result and counts for every representation

- Filter one source set under each of the linear, hash and ordered representations
- Verify the predicate ran once per unique key and the observation reports both counts
   - Expected: filter_test_calls equals `2)  # oracle: the duplicate insert is ignored, so the predicate runs for exac... (full value in folded executable source)`
   - Expected: completed.result.snapshot_values() equals `["a"]`
   - Expected: event.site_id equals `ast-filter-source`
   - Expected: event.target_profile_id equals `native-test`
   - Expected: event.evaluated equals `2)  # oracle: two unique keys (a, b) were evaluated`
   - Expected: event.accepted equals `1)  # oracle: only the key a satisfies filter_keep_a`
   - Expected: source.snapshot_values() equals `["a", "b"]`
   - Expected: completed.result.site_id equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter one source set under each of the linear, hash and ordered representations")
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    var source = AdaptiveTextSet.with_attribute(adaptive_set_default_profile(), "ast-filter-source", "native-test", attribute)
    source.insert("b")
    source.insert("a")
    source.insert("a")
    filter_test_calls = 0
    val completed = adaptive_set_filter_observed(source, filter_keep_a).unwrap()
    step("Verify the predicate ran once per unique key and the observation reports both counts")
    expect(filter_test_calls).to_equal(2)  # oracle: the duplicate insert is ignored, so the predicate runs for exactly two unique keys
    expect(completed.result.snapshot_values()).to_equal(["a"])
    val event = completed.observation.unwrap()
    expect(event.site_id).to_equal("ast-filter-source")
    expect(event.target_profile_id).to_equal("native-test")
    expect(event.evaluated).to_equal(2)  # oracle: two unique keys (a, b) were evaluated
    expect(event.accepted).to_equal(1)  # oracle: only the key a satisfies filter_keep_a
    expect(source.snapshot_values()).to_equal(["a", "b"])
    # The derived collection has no source AST identity of its own.
    expect(completed.result.site_id).to_equal("")
```

</details>

#### omits empty-input selectivity and reports exact all/none counts

- Filter an empty set with a predicate that would fail if it were called
   - Expected: filter_test_calls equals `0)  # oracle: an empty source gives the predicate nothing to evaluate`
   - Expected: empty.result.snapshot_values() equals `[]`
- Filter a one-member set keeping everything and then keeping nothing
   - Expected: all.observation.unwrap().evaluated equals `1)  # oracle: the single stored key b is evaluated`
   - Expected: all.observation.unwrap().accepted equals `1)  # oracle: filter_keep_all accepts the single key`
   - Expected: none.observation.unwrap().evaluated equals `1)  # oracle: the single stored key b is evaluated`
   - Expected: none.observation.unwrap().accepted equals `0)  # oracle: filter_keep_none accepts no key`
   - Expected: none.result.snapshot_values() equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter an empty set with a predicate that would fail if it were called")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "native-test")
filter_test_calls = 0
val empty = adaptive_set_filter_observed(source, filter_fail_on_b).unwrap()
expect(filter_test_calls).to_equal(0)  # oracle: an empty source gives the predicate nothing to evaluate

expect(empty.result.snapshot_values()).to_equal([])
expect(empty.observation).to_be_nil()
source.insert("b")
step("Filter a one-member set keeping everything and then keeping nothing")
val all = adaptive_set_filter_observed(source, filter_keep_all).unwrap()
val none = adaptive_set_filter_observed(source, filter_keep_none).unwrap()
expect(all.observation.unwrap().evaluated).to_equal(1)  # oracle: the single stored key b is evaluated
expect(all.observation.unwrap().accepted).to_equal(1)  # oracle: filter_keep_all accepts the single key
expect(none.observation.unwrap().evaluated).to_equal(1)  # oracle: the single stored key b is evaluated
expect(none.observation.unwrap().accepted).to_equal(0)  # oracle: filter_keep_none accepts no key
expect(none.result.snapshot_values()).to_equal([])
```

</details>

#### returns no completed event or partial result after predicate failure

- Filter a three-member set with a predicate that fails on the second key
- Verify the predicate stopped at the failing key and the error text is returned
   - Expected: filter_test_calls equals `2)  # oracle: the sorted walk calls the predicate on a and b, then stops at t... (full value in folded executable source)`
   - Expected: source.snapshot_values() equals `["a", "b", "c"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter a three-member set with a predicate that fails on the second key")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "native-test")
source.insert("a")
source.insert("b")
source.insert("c")
filter_test_calls = 0
val failed = adaptive_set_filter_observed(source, filter_fail_on_b)
step("Verify the predicate stopped at the failing key and the error text is returned")
expect(filter_test_calls).to_equal(2)  # oracle: the sorted walk calls the predicate on a and b, then stops at the failure
expect(failed.is_err()).to_be(true)
match failed:
    case Err(reason): expect(reason).to_equal("predicate failed at b")
    case Ok(_): assert(false)
expect(source.snapshot_values()).to_equal(["a", "b", "c"])
```

</details>

#### requires both source and target identities before observing

- Build one set without a site identity and one without a target identity
- Verify the observed filter refuses both sets


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build one set without a site identity and one without a target identity")
val no_site = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "", "native-test")
val no_target = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "")
step("Verify the observed filter refuses both sets")
expect(adaptive_set_filter_observed(no_site, filter_keep_all).is_err()).to_be(true)
expect(adaptive_set_filter_observed(no_target, filter_keep_all).is_err()).to_be(true)
```

</details>

#### rejects incomplete snapshots before calling the predicate

- Make the stored size disagree with the snapshot cardinality
- Verify the filter is refused before the predicate is ever called
   - Expected: filter_test_calls equals `0)  # oracle: the refusal happens before any predicate call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Make the stored size disagree with the snapshot cardinality")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "native-test")
source.insert("a")
# Models the observable invariant after a dropped backing-array push;
# this is not allocator fault-injection evidence.
source.size = 2
filter_test_calls = 0
step("Verify the filter is refused before the predicate is ever called")
expect(adaptive_set_filter_observed(source, filter_keep_a).is_err()).to_be(true)
expect(filter_test_calls).to_equal(0)  # oracle: the refusal happens before any predicate call
```

</details>

#### rejects a same-length snapshot with duplicate physical keys

- Plant duplicate physical keys behind a matching stored size
- Verify the duplicate snapshot is refused with no predicate call
   - Expected: filter_test_calls equals `0)  # oracle: the refusal happens before any predicate call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Plant duplicate physical keys behind a matching stored size")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "native-test")
source.linear_values = ["a", "a"]
source.size = 2
filter_test_calls = 0
step("Verify the duplicate snapshot is refused with no predicate call")
expect(adaptive_set_filter_observed(source, filter_keep_a).is_err()).to_be(true)
expect(filter_test_calls).to_equal(0)  # oracle: the refusal happens before any predicate call
```

</details>

#### owns result storage independently of the source

- Filter a one-member set and then grow the returned set
- Verify the source kept its single member while the result grew
   - Expected: source.snapshot_values() equals `["a"]`
   - Expected: output.snapshot_values() equals `["a", "b"]`
   - Expected: completed.observation.unwrap().accepted equals `1)  # oracle: filter_keep_all accepted the single source key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter a one-member set and then grow the returned set")
var source = AdaptiveTextSet.with_site_and_target(adaptive_set_default_profile(), "ast-filter", "native-test")
source.insert("a")
val completed = adaptive_set_filter_observed(source, filter_keep_all).unwrap()
var output = completed.result
output.insert("b")
step("Verify the source kept its single member while the result grew")
expect(source.snapshot_values()).to_equal(["a"])
expect(output.snapshot_values()).to_equal(["a", "b"])
expect(completed.observation.unwrap().accepted).to_equal(1)  # oracle: filter_keep_all accepted the single source key
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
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

- Canonical SPipe generation for source `185b8cc96f1b74edf84c6fec76a932dab42e05b89ae7faad36b5f4e7460dca01`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `185b8cc96f1b74edf84c6fec76a932dab42e05b89ae7faad36b5f4e7460dca01`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `185b8cc96f1b74edf84c6fec76a932dab42e05b89ae7faad36b5f4e7460dca01`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/collections/adaptive_set_filter_spec.spl
mirror: doc/06_spec/01_unit/lib/collections/adaptive_set_filter_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/collections/adaptive_set_filter_spec.spl:55:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns the actual unique result and counts for every representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_set_filter_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'omits empty-input selectivity and reports exact all/none counts' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_set_filter_spec.spl:97:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns no completed event or partial result after predicate failure' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/collections/adaptive_set_filter_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
