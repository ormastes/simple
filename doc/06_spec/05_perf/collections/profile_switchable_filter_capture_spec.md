# Shared filter selectivity capture

> For the collection owners of `src/lib/nogc_sync_mut/sffi/collection_capture.spl`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Shared filter selectivity capture

For the collection owners of `src/lib/nogc_sync_mut/sffi/collection_capture.spl`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/collections/profile_switchable_filter_capture_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For the collection owners of `src/lib/nogc_sync_mut/sffi/collection_capture.spl`
and the adaptive set filter in `adaptive_set_filter.spl`. It pins the measured
load contract REQ-PSC-003: a completed filter publishes its selectivity
(accepted over evaluated, in millionths) to the shared bounded capture for
the stable `ast://` site of the container, weighted across repeated filters of
that site, while an empty or failed filter publishes nothing.

## Operator workflow
Run `bin/simple test test/05_perf/collections/profile_switchable_filter_capture_spec.spl`.
The scenario opens a capture for the target `x86_64-v3`, runs several
observed filters over text sets, then reads the captured metric rows back.

## Compatibility and limitations
Tagged in-development: it is skipped in whole-suite runs and counted in the
runner summary. It checks the selectivity metric only, not allocation, RSS or
latency. A site that is not an admitted `ast://` identity must not break the
filter result, it only drops the capture row.

## Verification guidance and troubleshooting
A failure means selectivity was mis-weighted across repeated filters of one
site (one accepted of three evaluated plus one of one gives one half, 500000
millionths), a failed or empty filter leaked a metric row, or an invalid
capture site corrupted the filter result.

## Scenarios

### shared filter selectivity capture

#### publishes weighted completed observations and omits empty or failed filters

- Open a capture and run observed filters of differing selectivity over text sets
   - Expected: first_result.observation.unwrap().evaluated equals `3)  # oracle: the first filtered set was given three keys a, b and c`
   - Expected: first_result.observation.unwrap().accepted equals `1)  # oracle: only key "a" passes keep_a, so one of three is accepted`
   - Expected: second_result.observation.unwrap().evaluated equals `1)  # oracle: the second set holds the single key d`
   - Expected: second_result.observation.unwrap().accepted equals `1)  # oracle: keep_all accepts the one evaluated key`
   - Expected: rejected_result.observation.unwrap().accepted equals `0)  # oracle: keep_none rejects every key`
- Finish the capture and read the per-site selectivity rows
   - Expected: captured_filter_selectivity(body, site) equals `500000)  # oracle: two accepted of four evaluated is 0.5, i.e. 500000 millionths`
   - Expected: captured_filter_selectivity(body, rejected_site) equals `0)  # oracle: nothing accepted gives selectivity zero`
   - Expected: captured_filter_selectivity(body, empty_site) equals `-1)  # oracle: -1 is the helper sentinel for an omitted row`
   - Expected: captured_filter_selectivity(body, failed_site) equals `-1)  # oracle: -1 is the helper sentinel for an omitted row`
- Run a filter on a container whose site is not admitted and check the result survives
   - Expected: completed_despite_capture_error.result.snapshot_values() equals `["kept"]`
   - Expected: completed_despite_capture_error.observation.unwrap().evaluated equals `1)  # oracle: the invalid-site set holds the single key kept`
   - Expected: completed_despite_capture_error.observation.unwrap().accepted equals `1)  # oracle: keep_all accepts the one evaluated key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 62 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-003: lookup and hit/miss distribution is recorded per stable site
step("Open a capture and run observed filters of differing selectivity over text sets")
val target = "x86_64-v3"
val site = "ast://perf/filter/weighted#stable"
val rejected_site = "ast://perf/filter/rejected#stable"
val empty_site = "ast://perf/filter/empty#stable"
val failed_site = "ast://perf/filter/failed#stable"
expect(collection_capture_begin(target)).to_be(true)

var first = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), site, target)
first.insert("a")
first.insert("b")
first.insert("c")
val first_result = adaptive_set_filter_observed(first, filter_capture_keep_a).unwrap()
expect(first_result.observation.unwrap().evaluated).to_equal(3)  # oracle: the first filtered set was given three keys a, b and c
expect(first_result.observation.unwrap().accepted).to_equal(1)  # oracle: only key "a" passes keep_a, so one of three is accepted

var second = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), site, target)
second.insert("d")
val second_result = adaptive_set_filter_observed(second, filter_capture_keep_all).unwrap()
expect(second_result.observation.unwrap().evaluated).to_equal(1)  # oracle: the second set holds the single key d
expect(second_result.observation.unwrap().accepted).to_equal(1)  # oracle: keep_all accepts the one evaluated key

var rejected = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), rejected_site, target)
rejected.insert("a")
rejected.insert("b")
val rejected_result = adaptive_set_filter_observed(rejected, filter_capture_keep_none).unwrap()
expect(rejected_result.observation.unwrap().accepted).to_equal(0)  # oracle: keep_none rejects every key

val empty = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), empty_site, target)
val empty_result = adaptive_set_filter_observed(empty, filter_capture_keep_all).unwrap()
expect(empty_result.observation).to_be_nil()

var failed = AdaptiveTextSet.with_site_and_target(
    adaptive_set_default_profile(), failed_site, target)
failed.insert("a")
val failed_result = adaptive_set_filter_observed(failed, filter_capture_fail)
expect(failed_result.is_err()).to_be(true)

step("Finish the capture and read the per-site selectivity rows")
val body = collection_capture_finish() ?? ""
expect(captured_filter_selectivity(body, site)).to_equal(500000)  # oracle: two accepted of four evaluated is 0.5, i.e. 500000 millionths
expect(captured_filter_selectivity(body, rejected_site)).to_equal(0)  # oracle: nothing accepted gives selectivity zero
expect(captured_filter_selectivity(body, empty_site)).to_equal(-1)  # oracle: -1 is the helper sentinel for an omitted row
expect(captured_filter_selectivity(body, failed_site)).to_equal(-1)  # oracle: -1 is the helper sentinel for an omitted row

expect(collection_capture_begin(target)).to_be(true)
step("Run a filter on a container whose site is not admitted and check the result survives")
var invalid_capture_source = AdaptiveTextSet.with_profile(adaptive_set_default_profile())
invalid_capture_source.insert("kept")
invalid_capture_source.site_id = "not-an-admitted-site"
invalid_capture_source.target_profile_id = target
val completed_despite_capture_error = adaptive_set_filter_observed(
    invalid_capture_source, filter_capture_keep_all).unwrap()
expect(completed_despite_capture_error.result.snapshot_values()).to_equal(["kept"])
expect(completed_despite_capture_error.observation.unwrap().evaluated).to_equal(1)  # oracle: the invalid-site set holds the single key kept
expect(completed_despite_capture_error.observation.unwrap().accepted).to_equal(1)  # oracle: keep_all accepts the one evaluated key
expect(collection_capture_finish()).to_be_nil()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003:`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e1b30588702cad5e964da8bdc339a47ffbc35e97cb66b60346b463de72a58a43`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e1b30588702cad5e964da8bdc339a47ffbc35e97cb66b60346b463de72a58a43`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e1b30588702cad5e964da8bdc339a47ffbc35e97cb66b60346b463de72a58a43`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 05_perf/collections/profile_switchable_filter_capture_spec.spl
mirror: doc/06_spec/05_perf/collections/profile_switchable_filter_capture_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/05_perf/collections/profile_switchable_filter_capture_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/05_perf/collections/profile_switchable_filter_capture_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
