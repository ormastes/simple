# adaptive_trace_observation_mcdc_spec

> adaptive_trace_observation turns one adaptive-container observation into trace

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_trace_observation_mcdc_spec

adaptive_trace_observation turns one adaptive-container observation into trace

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_trace_observation_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
adaptive_trace_observation turns one adaptive-container observation into trace
data records and folds drained records back into a workload prior. Readers are
trace-provider and collection authors who need the exact record set per binding
and the exact fold rules, including the cases where nothing is emitted.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_trace_observation_mcdc_spec.spl
## Compatibility and limitations
Observations are built as plain values, never from a live container, so the spec
does not depend on the collection-capture externs of the interpreter seed.
## Verification guidance and troubleshooting
A RED record-count scenario means a zero site id stopped suppressing its record;
a RED fold scenario means the ordered-epoch rule or the missing-record rule moved.

## Scenarios

### Adaptive trace observation

#### maps each representation to its own epoch

- Ask for the epoch of linear, hash and ordered storage
- Verify they are the documented 1, 2, 3
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: linear equals `1)  # oracle: epoch table, linear first`
   - Expected: hash equals `2)  # oracle: epoch table, hash second`
   - Expected: ordered equals `3)  # oracle: epoch table, ordered third`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Ask for the epoch of linear, hash and ordered storage")
val linear = adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear)
val hash = adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Hash)
val ordered = adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Ordered)
step("Verify they are the documented 1, 2, 3")
expect(linear).to_equal(1)  # oracle: epoch table, linear first
expect(hash).to_equal(2)  # oracle: epoch table, hash second
expect(ordered).to_equal(3)  # oracle: epoch table, ordered third
```

</details>

#### emits one record per non-zero site id and none for zero ids

- Build records for a full binding, then each binding with one site id zeroed
- Verify the record counts and the lookup record payload
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: all.len() equals `3)  # oracle: lookup, size and transition each present`
   - Expected: no_lookup.len() equals `2)  # oracle: the lookup record is dropped`
   - Expected: no_size.len() equals `2)  # oracle: the size record is dropped`
   - Expected: no_transition.len() equals `2)  # oracle: the transition record is dropped`
   - Expected: none.len() equals `0)  # oracle: every site id is zero`
   - Expected: all[0].representation_epoch equals `2)  # oracle: hash epoch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build records for a full binding, then each binding with one site id zeroed")
val seen = observed(AdaptiveSetAlgorithm.Hash, 10, 4, 6)
val all = adaptive_trace_records_v1(seen, binding(21, 22, 23))
val no_lookup = adaptive_trace_records_v1(seen, binding(0, 22, 23))
val no_size = adaptive_trace_records_v1(seen, binding(21, 0, 23))
val no_transition = adaptive_trace_records_v1(seen, binding(21, 22, 0))
val none = adaptive_trace_records_v1(seen, binding(0, 0, 0))
step("Verify the record counts and the lookup record payload")
expect(all.len()).to_equal(3)  # oracle: lookup, size and transition each present
expect(no_lookup.len()).to_equal(2)  # oracle: the lookup record is dropped
expect(no_size.len()).to_equal(2)  # oracle: the size record is dropped
expect(no_transition.len()).to_equal(2)  # oracle: the transition record is dropped
expect(none.len()).to_equal(0)  # oracle: every site id is zero
expect(all[0].representation_epoch).to_equal(2)  # oracle: hash epoch
```

</details>

#### publishes through an enabled sink and counts only admitted records

- Publish three records to an admitting sink, a refusing sink and a disabled sink
- Verify admission counts and that a disabled sink was never touched
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: admitted equals `3)  # oracle: three non-zero site ids, all admitted`
   - Expected: open.records.len() equals `3`
   - Expected: refused equals `0)  # oracle: the sink admits nothing`
   - Expected: skipped equals `0)  # oracle: disabled sink returns early`
   - Expected: closed.records.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Publish three records to an admitting sink, a refusing sink and a disabled sink")
val seen = observed(AdaptiveSetAlgorithm.Linear, 3, 1, 2)
val open = BufferSink(records: [], on: true, admit: true)
val refusing = BufferSink(records: [], on: true, admit: false)
val closed = BufferSink(records: [], on: false, admit: true)
val admitted = adaptive_trace_publish_v1(seen, binding(21, 22, 23), open)
val refused = adaptive_trace_publish_v1(seen, binding(21, 22, 23), refusing)
val skipped = adaptive_trace_publish_v1(seen, binding(21, 22, 23), closed)
step("Verify admission counts and that a disabled sink was never touched")
expect(admitted).to_equal(3)  # oracle: three non-zero site ids, all admitted
expect(open.records.len()).to_equal(3)
expect(refused).to_equal(0)  # oracle: the sink admits nothing
expect(skipped).to_equal(0)  # oracle: disabled sink returns early
expect(closed.records.len()).to_equal(0)
```

</details>

#### folds lookup and size records into a prior

- Publish a hash-epoch observation and fold the drained records
- Verify counts and that a hash epoch carries no probe or collision evidence
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: prior.lookup_count_p95 equals `10)  # oracle: lookup record count`
   - Expected: prior.miss_count_p95 equals `4)  # oracle: lookup record aux`
   - Expected: prior.hit_count_p95 equals `6)  # oracle: lookups minus misses`
   - Expected: prior.size_p95 equals `6)  # oracle: size record count is the peak`
   - Expected: prior.hash_probe_count_p95 equals `-1)  # oracle: -1 means not measured`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Publish a hash-epoch observation and fold the drained records")
val sink = BufferSink(records: [], on: true, admit: true)
adaptive_trace_publish_v1(observed(AdaptiveSetAlgorithm.Hash, 10, 4, 6), binding(21, 22, 23), sink)
val prior = adaptive_workload_profile_from_records_v1(sink.records, binding(21, 22, 23), "ast://trace#1", "t", profile()).unwrap()
step("Verify counts and that a hash epoch carries no probe or collision evidence")
expect(prior.lookup_count_p95).to_equal(10)  # oracle: lookup record count
expect(prior.miss_count_p95).to_equal(4)  # oracle: lookup record aux
expect(prior.hit_count_p95).to_equal(6)  # oracle: lookups minus misses
expect(prior.size_p95).to_equal(6)  # oracle: size record count is the peak
expect(prior.hash_probe_count_p95).to_equal(-1)  # oracle: -1 means not measured
```

</details>

#### turns an ordered epoch into probe and collision evidence at the larger of lookups and the promotion count

- Fold an ordered observation with many lookups and one with few
- Verify the probe count is max(lookups, promotion count) and collisions equal it
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: high.hash_probe_count_p95 equals `9)  # oracle: 9 lookups exceed the promotion count 4`
   - Expected: high.hash_collision_count_p95 equals `9`
   - Expected: low.hash_probe_count_p95 equals `4)  # oracle: 2 lookups are below the promotion count 4`
   - Expected: low.hash_collision_count_p95 equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Fold an ordered observation with many lookups and one with few")
val many = BufferSink(records: [], on: true, admit: true)
adaptive_trace_publish_v1(observed(AdaptiveSetAlgorithm.Ordered, 9, 1, 3), binding(21, 22, 23), many)
val few = BufferSink(records: [], on: true, admit: true)
adaptive_trace_publish_v1(observed(AdaptiveSetAlgorithm.Ordered, 2, 0, 3), binding(21, 22, 23), few)
val high = adaptive_workload_profile_from_records_v1(many.records, binding(21, 22, 23), "s", "t", profile()).unwrap()
val low = adaptive_workload_profile_from_records_v1(few.records, binding(21, 22, 23), "s", "t", profile()).unwrap()
step("Verify the probe count is max(lookups, promotion count) and collisions equal it")
expect(high.hash_probe_count_p95).to_equal(9)  # oracle: 9 lookups exceed the promotion count 4
expect(high.hash_collision_count_p95).to_equal(9)
expect(low.hash_probe_count_p95).to_equal(4)  # oracle: 2 lookups are below the promotion count 4
expect(low.hash_collision_count_p95).to_equal(4)
```

</details>

#### returns no prior when neither a lookup nor a size record is present

- Fold an empty record list and a list holding only an unrelated site
- Verify both give None
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Fold an empty record list and a list holding only an unrelated site")
val unrelated = [record_at(99, measured(5), measured(0))]
step("Verify both give None")
expect(adaptive_workload_profile_from_records_v1([], binding(21, 22, 23), "s", "t", profile()).is_none()).to_be(true)
expect(adaptive_workload_profile_from_records_v1(unrelated, binding(21, 22, 23), "s", "t", profile()).is_none()).to_be(true)
```

</details>

#### folds with only a size record or only a lookup record

- Fold a list with just the size site, then one with just the lookup site
- Verify the missing half reads as zero
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: size_prior.size_p95 equals `5)  # oracle: size record count`
   - Expected: size_prior.lookup_count_p95 equals `0)  # oracle: no lookup record`
   - Expected: lookup_prior.lookup_count_p95 equals `8)  # oracle: lookup record count`
   - Expected: lookup_prior.size_p95 equals `0)  # oracle: no size record`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Fold a list with just the size site, then one with just the lookup site")
val only_size = [record_at(22, measured(5), measured(0))]
val only_lookup = [record_at(21, measured(8), measured(3))]
val size_prior = adaptive_workload_profile_from_records_v1(only_size, binding(21, 22, 23), "s", "t", profile()).unwrap()
val lookup_prior = adaptive_workload_profile_from_records_v1(only_lookup, binding(21, 22, 23), "s", "t", profile()).unwrap()
step("Verify the missing half reads as zero")
expect(size_prior.size_p95).to_equal(5)  # oracle: size record count
expect(size_prior.lookup_count_p95).to_equal(0)  # oracle: no lookup record
expect(lookup_prior.lookup_count_p95).to_equal(8)  # oracle: lookup record count
expect(lookup_prior.size_p95).to_equal(0)  # oracle: no size record
```

</details>

#### treats a record with an unmeasured count as absent and an unmeasured aux as zero

- Fold a lookup record whose count is not measured, then one whose aux is not measured
- Verify the unmeasured count yields zero lookups and the unmeasured aux yields zero misses
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: absent.lookup_count_p95 equals `0)  # oracle: an unmeasured count is reported as not found`
   - Expected: absent.size_p95 equals `2)  # oracle: the size record is still measured`
   - Expected: zero_aux.lookup_count_p95 equals `6)  # oracle: lookup count is measured`
   - Expected: zero_aux.miss_count_p95 equals `0)  # oracle: unmeasured aux falls back to zero`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Fold a lookup record whose count is not measured, then one whose aux is not measured")
val bad_count = [record_at(21, data_metric_not_measured_v1(), measured(1)),
    record_at(22, measured(2), measured(0))]
val bad_aux = [record_at(21, measured(6), data_metric_not_measured_v1())]
val absent = adaptive_workload_profile_from_records_v1(bad_count, binding(21, 22, 23), "s", "t", profile()).unwrap()
val zero_aux = adaptive_workload_profile_from_records_v1(bad_aux, binding(21, 22, 23), "s", "t", profile()).unwrap()
step("Verify the unmeasured count yields zero lookups and the unmeasured aux yields zero misses")
expect(absent.lookup_count_p95).to_equal(0)  # oracle: an unmeasured count is reported as not found
expect(absent.size_p95).to_equal(2)  # oracle: the size record is still measured
expect(zero_aux.lookup_count_p95).to_equal(6)  # oracle: lookup count is measured
expect(zero_aux.miss_count_p95).to_equal(0)  # oracle: unmeasured aux falls back to zero
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `03a7fa3aa240e6a5f8ebbe69eb1ebb08432420dc0931d5f44e78fca9ca60e091`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `03a7fa3aa240e6a5f8ebbe69eb1ebb08432420dc0931d5f44e78fca9ca60e091`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `03a7fa3aa240e6a5f8ebbe69eb1ebb08432420dc0931d5f44e78fca9ca60e091`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_trace_observation_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_trace_observation_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_trace_observation_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_trace_observation_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_trace_observation_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
