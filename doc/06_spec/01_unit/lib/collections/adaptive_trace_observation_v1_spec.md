# adaptive_trace_observation_v1_spec

> Adaptive containers publish their workload through the trace data-observation

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_trace_observation_v1_spec

Adaptive containers publish their workload through the trace data-observation

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Adaptive containers publish their workload through the trace data-observation
pipeline (DataObservationV1 records into a DataObservationSinkV1 port) and the
runtime switch for that profiling is the trace observer switch itself,
derived from the `simple.trace/observer-v1` aspect extension. Readers are
collection and trace-provider authors.
## Operator workflow
bin/simple test test/01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl
## Compatibility and limitations
Interpreter lane. Maps are built with `with_profile` and never `put`: the Rust
seed used in this lane lacks the `spl_ordered_key_cmp` and
`spl_collection_capture_note_*` externs, so insertion and site-capture paths are
covered by the sibling adaptive specs once a backed binary runs them.
## Verification guidance and troubleshooting
A RED that shows a non-zero counter on a profiling-off container means the
early return in AdaptiveMap.get/contains_key was bypassed; fix the container.

## Scenarios

### Adaptive container observation through the trace data pipeline

#### runs no counter and no lookup-driven switch when profiling is off

- Seed two identical linear maps, one with profiling off and one with it on
- Read the same keys through both maps and compare their answers and counters
   - Expected: off.get(0) == on.get(0) is true
   - Expected: off.get(0) == Some(10) is true
   - Expected: off.get(7) == on.get(7) is true
   - Expected: off.get(7).is_none() is true
   - Expected: off.contains_key(1) equals `on.contains_key(1)`
   - Expected: off.profiling_enabled() is false
   - Expected: off.observed_lookups equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.observed_misses equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.observed_hits equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.lookups_since_switch equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.last_linear_lookup_comparisons equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.live_hash_lookups equals `0)  # oracle: profiling is off, so this counter never moves`
   - Expected: off.selected_algorithm() == AdaptiveSetAlgorithm.Linear is true
   - Expected: on.observed_lookups equals `3)  # oracle: three lookups were made (get 0, get 7, contains_key 1`
   - Expected: on.observed_hits equals `2)  # oracle: keys 0 and 1 are present, so two lookups hit`
   - Expected: on.observed_misses equals `1)  # oracle: key 7 is absent, so one lookup missed`
   - Expected: on.lookups_since_switch equals `3)  # oracle: no switch happened, so the window equals the three lookups`
   - Expected: on.last_linear_lookup_comparisons equals `2)  # oracle: contains_key(1) scans the two-entry linear array and finds key ... (full value in folded executable source)`
- Repeat lookups on a profiling-off set and confirm it neither counts nor switches
   - Expected: set does not contain `i`
   - Expected: set.profiling_enabled() is false
   - Expected: set.observation().lookups equals `0)  # oracle: profiling is off, so the set records no lookups`
   - Expected: set.selected_algorithm() == AdaptiveSetAlgorithm.Linear is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
# Three lookups: one below the promotion count, so the on side still
# answers from linear storage (a promoted auto map probes Map buckets
# through hash_key, which the seed's dict lowering lacks).
step("Seed two identical linear maps, one with profiling off and one with it on")
var off = sited_map(false)
var on = sited_map(true)
step("Read the same keys through both maps and compare their answers and counters")
expect(off.get(0) == on.get(0)).to_equal(true)
expect(off.get(0) == Some(10)).to_equal(true)
expect(off.get(7) == on.get(7)).to_equal(true)
expect(off.get(7).is_none()).to_equal(true)
expect(off.contains_key(1)).to_equal(on.contains_key(1))
expect(off.profiling_enabled()).to_equal(false)
expect(off.observed_lookups).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.observed_misses).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.observed_hits).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.lookups_since_switch).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.last_linear_lookup_comparisons).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.live_hash_lookups).to_equal(0)  # oracle: profiling is off, so this counter never moves
expect(off.selected_algorithm() == AdaptiveSetAlgorithm.Linear).to_equal(true)
expect(on.observed_lookups).to_equal(3)  # oracle: three lookups were made (get 0, get 7, contains_key 1)
expect(on.observed_hits).to_equal(2)  # oracle: keys 0 and 1 are present, so two lookups hit
expect(on.observed_misses).to_equal(1)  # oracle: key 7 is absent, so one lookup missed
expect(on.lookups_since_switch).to_equal(3)  # oracle: no switch happened, so the window equals the three lookups
expect(on.last_linear_lookup_comparisons).to_equal(2)  # oracle: contains_key(1) scans the two-entry linear array and finds key 1 second
step("Repeat lookups on a profiling-off set and confirm it neither counts nor switches")
var set: AdaptiveSet<i64> = AdaptiveSet.with_profile(profile())
set.set_profiling(false)
for i in 0..6:
    expect(set.contains(i)).to_equal(false)
expect(set.profiling_enabled()).to_equal(false)
expect(set.observation().lookups).to_equal(0)  # oracle: profiling is off, so the set records no lookups
expect(set.selected_algorithm() == AdaptiveSetAlgorithm.Linear).to_equal(true)
```

</details>

#### publishes the lookup window, size and representation as valid observation records

- Look up three keys in a profiling-on map
- Publish the observation to a buffer sink and read the three records back
   - Expected: adaptive_trace_publish_v1(map.observation(), binding(), sink) equals `3)  # oracle: three sites (lookup, size, transition) are published`
   - Expected: sink.records.len() equals `3)  # oracle: the sink admitted all three published records`
   - Expected: lookup.kind == DataObservationKindV1.CollectionOp is true
   - Expected: lookup.op == DataCollectionOpV1.Lookup is true
   - Expected: measured(lookup.count) equals `3)  # oracle: three lookups were made`
   - Expected: measured(lookup.aux) equals `1)  # oracle: keys 0 and 1 are present and key 2 is absent, so one miss`
   - Expected: lookup.generation equals `7)  # oracle: the binding fixture carries generation 7`
   - Expected: lookup.module_instance equals `3)  # oracle: the binding fixture carries module instance 3`
   - Expected: lookup.representation_epoch equals `adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear)`
   - Expected: size.op == DataCollectionOpV1.Insert is true
   - Expected: measured(size.count) equals `2)  # oracle: the map holds two entries`
   - Expected: measured(size.aux) equals `2)  # oracle: the observed peak size is two entries`
   - Expected: transition.kind == DataObservationKindV1.RepresentationTransition is true
   - Expected: measured(transition.count) equals `adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear) as i64`
   - Expected: transition.aux.state == DataMetricStateV1.NotMeasured is true
- Verify every record is valid and survives an encode and decode round trip
   - Expected: data_observation_valid_v1(r) is true
   - Expected: data_observation_decode_v1(bytes).unwrap().site_id equals `r.site_id`
- Verify a disabled sink receives nothing
   - Expected: adaptive_trace_publish_v1(map.observation(), binding(), closed) equals `0)  # oracle: a disabled sink admits no record`
   - Expected: closed.records.len() equals `0)  # oracle: nothing was buffered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Look up three keys in a profiling-on map")
var map = sited_map(true)
for i in 0..3:
    map.get(i)
step("Publish the observation to a buffer sink and read the three records back")
val sink = BufferSink(records: [], on: true)
expect(adaptive_trace_publish_v1(map.observation(), binding(), sink)).to_equal(3)  # oracle: three sites (lookup, size, transition) are published
expect(sink.records.len()).to_equal(3)  # oracle: the sink admitted all three published records
val lookup = find(sink.records, 21)
expect(lookup.kind == DataObservationKindV1.CollectionOp).to_equal(true)
expect(lookup.op == DataCollectionOpV1.Lookup).to_equal(true)
expect(measured(lookup.count)).to_equal(3)  # oracle: three lookups were made
expect(measured(lookup.aux)).to_equal(1)  # oracle: keys 0 and 1 are present and key 2 is absent, so one miss
expect(lookup.generation).to_equal(7)  # oracle: the binding fixture carries generation 7
expect(lookup.module_instance).to_equal(3)  # oracle: the binding fixture carries module instance 3
expect(lookup.representation_epoch).to_equal(adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear))
val size = find(sink.records, 22)
expect(size.op == DataCollectionOpV1.Insert).to_equal(true)
expect(measured(size.count)).to_equal(2)  # oracle: the map holds two entries
expect(measured(size.aux)).to_equal(2)  # oracle: the observed peak size is two entries
val transition = find(sink.records, 23)
expect(transition.kind == DataObservationKindV1.RepresentationTransition).to_equal(true)
expect(measured(transition.count)).to_equal(adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear) as i64)
expect(transition.aux.state == DataMetricStateV1.NotMeasured).to_equal(true)
step("Verify every record is valid and survives an encode and decode round trip")
for r in sink.records:
    expect(data_observation_valid_v1(r)).to_equal(true)
    val bytes = data_observation_encode_v1(r).unwrap()
    expect(data_observation_decode_v1(bytes).unwrap().site_id).to_equal(r.site_id)
step("Verify a disabled sink receives nothing")
val closed = BufferSink(records: [], on: false)
expect(adaptive_trace_publish_v1(map.observation(), binding(), closed)).to_equal(0)  # oracle: a disabled sink admits no record
expect(closed.records.len()).to_equal(0)  # oracle: nothing was buffered
```

</details>

#### feeds a DataObservationAggregatorV1 through the sink port and drains the same counts

- Register the three sites with an aggregator and start a dynamic trace session
   - Expected: sink.enabled() is false
   - Expected: sink.enabled() is true
- Look up three keys in a profiling-on map and publish its observation through the aggregator sink
   - Expected: adaptive_trace_publish_v1(map.observation(), binding(), sink) equals `3)  # oracle: three sites were published`
- Drain the aggregator and verify the drained records carry the same counts
   - Expected: measured(find(drained.records, 21).count) equals `3)  # oracle: three lookups were made`
   - Expected: measured(find(drained.records, 21).aux) equals `1)  # oracle: keys 0 and 1 are present and key 2 is absent, so one miss`
   - Expected: measured(find(drained.records, 22).count) equals `2)  # oracle: the map holds two entries`
   - Expected: measured(find(drained.records, 23).count) equals `adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear) as i64`
   - Expected: drained.complete is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Register the three sites with an aggregator and start a dynamic trace session")
val sites = [
    DataSiteV1(site_id: 21, kind: DataObservationKindV1.CollectionOp, schema_index: 0, attr_ordinal: 0, op: DataCollectionOpV1.Lookup),
    DataSiteV1(site_id: 22, kind: DataObservationKindV1.CollectionOp, schema_index: 0, attr_ordinal: 0, op: DataCollectionOpV1.Insert),
    DataSiteV1(site_id: 23, kind: DataObservationKindV1.RepresentationTransition, schema_index: 1, attr_ordinal: 0, op: DataCollectionOpV1.None)]
var agg = DataObservationAggregatorV1.create(DataSiteManifestV1(module_instance: 3, manifest_incarnation: 5, sites: sites)).unwrap()
val selection = TraceSelectionV1(manifest_incarnation: 5, sites: [
    TraceSiteV1(module_instance: 3, site_id: 21), TraceSiteV1(module_instance: 3, site_id: 22),
    TraceSiteV1(module_instance: 3, site_id: 23)])
agg.prepare(config(TraceInstrumentationV1.Dynamic), selection).unwrap()
val sink = DataObservationAggregatorSinkV1(aggregator: agg)
expect(sink.enabled()).to_equal(false)
agg.start(7).unwrap()
expect(sink.enabled()).to_equal(true)
step("Look up three keys in a profiling-on map and publish its observation through the aggregator sink")
var map = sited_map(true)
for i in 0..3:
    map.contains_key(i)
expect(adaptive_trace_publish_v1(map.observation(), binding(), sink)).to_equal(3)  # oracle: three sites were published
step("Drain the aggregator and verify the drained records carry the same counts")
val drained = agg.drain().unwrap()
expect(measured(find(drained.records, 21).count)).to_equal(3)  # oracle: three lookups were made
expect(measured(find(drained.records, 21).aux)).to_equal(1)  # oracle: keys 0 and 1 are present and key 2 is absent, so one miss
expect(measured(find(drained.records, 22).count)).to_equal(2)  # oracle: the map holds two entries
expect(measured(find(drained.records, 23).count)).to_equal(adaptive_trace_epoch_v1(AdaptiveSetAlgorithm.Linear) as i64)
expect(drained.complete).to_equal(true)
```

</details>

#### drives the switching decision from drained records exactly as the private counters do

- Fold the records of a warm linear map into a workload profile and apply it to a cold instance
   - Expected: warm.selected_algorithm() == AdaptiveSetAlgorithm.Linear is true
   - Expected: adaptive_set_workload_profile_matches(prior, "ast://spec/map", "spec-target") is true
   - Expected: prior.lookup_count_p95 equals `3)  # oracle: three lookups were published`
   - Expected: prior.hit_count_p95 equals `2)  # oracle: keys 0 and 1 are present`
   - Expected: prior.miss_count_p95 equals `1)  # oracle: key 2 is absent`
   - Expected: prior.size_p95 equals `2)  # oracle: the map holds two entries`
   - Expected: cold.apply_workload_profile(prior) is true
   - Expected: cold.selected_algorithm() == AdaptiveSetAlgorithm.Linear is true
- Fold a hot observation at the promotion count and verify the next instance starts in hash storage
   - Expected: next.apply_workload_profile(prior) is true
   - Expected: next.selected_algorithm() == AdaptiveSetAlgorithm.Hash is true
   - Expected: next.observed_lookups equals `0)  # oracle: applying a prior to a profiling-off instance counts no live loo... (full value in folded executable source)`
- Fold a wide observation and verify the next instance starts in hash storage by size
   - Expected: next.apply_workload_profile(prior) is true
   - Expected: next.selected_algorithm() == AdaptiveSetAlgorithm.Hash is true
- Fold an observation from live ordered storage and verify the next instance starts ordered
   - Expected: prior.hash_collision_count_p95 > prior.hash_probe_count_p95 / 4 is true
   - Expected: next.apply_workload_profile(prior) is true
   - Expected: next.selected_algorithm() == AdaptiveSetAlgorithm.Ordered is true
- Verify an empty record list folds into no workload profile
   - Expected: adaptive_workload_profile_from_records_v1([], binding(), "ast://spec/map", "spec-target", profile()).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 72 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
# Below the promotion count the live container stays linear; the fold
# of its records keeps the next instance linear as well.
step("Fold the records of a warm linear map into a workload profile and apply it to a cold instance")
var warm = sited_map(true)
for i in 0..3:
    warm.get(i)
expect(warm.selected_algorithm() == AdaptiveSetAlgorithm.Linear).to_equal(true)
val sink = BufferSink(records: [], on: true)
adaptive_trace_publish_v1(warm.observation(), binding(), sink)
match adaptive_workload_profile_from_records_v1(sink.records, binding(), "ast://spec/map", "spec-target", profile()):
    case Some(prior):
        expect(adaptive_set_workload_profile_matches(prior, "ast://spec/map", "spec-target")).to_equal(true)
        expect(prior.lookup_count_p95).to_equal(3)  # oracle: three lookups were published
        expect(prior.hit_count_p95).to_equal(2)  # oracle: keys 0 and 1 are present
        expect(prior.miss_count_p95).to_equal(1)  # oracle: key 2 is absent
        expect(prior.size_p95).to_equal(2)  # oracle: the map holds two entries
        var cold = sited_map(false)
        expect(cold.apply_workload_profile(prior)).to_equal(true)
        expect(cold.selected_algorithm() == AdaptiveSetAlgorithm.Linear).to_equal(true)
    case None:
        fail("records did not fold into a workload profile")
# At the promotion count the private counters move an auto map to
# hash (lookups_since_switch >= lookup_promotion_count); the folded
# prior reproduces that on a profiling-off instance. Same for size.
step("Fold a hot observation at the promotion count and verify the next instance starts in hash storage")
val hot = AdaptiveSetObservation(site_id: "ast://spec/map", target_profile_id: "spec-target",
    size: 2, peak_size: 2, lookups: 4, hits: 3, misses: 1, algorithm: AdaptiveSetAlgorithm.Linear)
val hot_sink = BufferSink(records: [], on: true)
adaptive_trace_publish_v1(hot, binding(), hot_sink)
match adaptive_workload_profile_from_records_v1(hot_sink.records, binding(), "ast://spec/map", "spec-target", profile()):
    case Some(prior):
        var next = sited_map(false)
        expect(next.apply_workload_profile(prior)).to_equal(true)
        expect(next.selected_algorithm() == AdaptiveSetAlgorithm.Hash).to_equal(true)
        expect(next.observed_lookups).to_equal(0)  # oracle: applying a prior to a profiling-off instance counts no live lookups
    case None:
        fail("hot records did not fold into a workload profile")
step("Fold a wide observation and verify the next instance starts in hash storage by size")
val wide = AdaptiveSetObservation(site_id: "ast://spec/map", target_profile_id: "spec-target",
    size: 3, peak_size: 3, lookups: 1, hits: 1, misses: 0, algorithm: AdaptiveSetAlgorithm.Linear)
val wide_sink = BufferSink(records: [], on: true)
adaptive_trace_publish_v1(wide, binding(), wide_sink)
match adaptive_workload_profile_from_records_v1(wide_sink.records, binding(), "ast://spec/map", "spec-target", profile()):
    case Some(prior):
        var next = sited_map(false)
        expect(next.apply_workload_profile(prior)).to_equal(true)
        expect(next.selected_algorithm() == AdaptiveSetAlgorithm.Hash).to_equal(true)
    case None:
        fail("wide records did not fold into a workload profile")
# A container that reached ordered storage live reports it; the fold
# reproduces that choice on the next instance.
step("Fold an observation from live ordered storage and verify the next instance starts ordered")
val ordered_live = AdaptiveSetObservation(site_id: "ast://spec/map", target_profile_id: "spec-target",
    size: 1, peak_size: 1, lookups: 9, hits: 2, misses: 7, algorithm: AdaptiveSetAlgorithm.Ordered)
val ordered_sink = BufferSink(records: [], on: true)
adaptive_trace_publish_v1(ordered_live, binding(), ordered_sink)
match adaptive_workload_profile_from_records_v1(ordered_sink.records, binding(), "ast://spec/map", "spec-target", profile()):
    case Some(prior):
        expect(prior.hash_collision_count_p95 > prior.hash_probe_count_p95 / 4).to_equal(true)
        # Empty: promote_to_ordered checks every present key through
        # spl_ordered_key_cmp, which this lane's seed does not back.
        var next: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(profile())
        next.site_id = "ast://spec/map"
        next.target_profile_id = "spec-target"
        next.set_profiling(false)
        expect(next.apply_workload_profile(prior)).to_equal(true)
        expect(next.selected_algorithm() == AdaptiveSetAlgorithm.Ordered).to_equal(true)
    case None:
        fail("ordered records did not fold into a workload profile")
step("Verify an empty record list folds into no workload profile")
expect(adaptive_workload_profile_from_records_v1([], binding(), "ast://spec/map", "spec-target", profile()).is_none()).to_equal(true)
```

</details>

#### toggles profiling at runtime from the trace observer configuration

- Resolve profiling from absent, off, dynamic and always-on trace configurations
   - Expected: data_observation_profiling_enabled_v1(None) is false
   - Expected: data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Off))) is false
   - Expected: data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Dynamic))) is true
   - Expected: data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.AlwaysOn))) is true
- Drive a map's profiling switch from the configuration and count lookups
   - Expected: map.observed_lookups equals `0)  # oracle: profiling is off, so the three lookups are not counted`
   - Expected: map.observed_lookups equals `3)  # oracle: profiling is on, so the three lookups are counted`
   - Expected: map.observed_lookups equals `3)  # oracle: a missing configuration turns profiling off, so the counter sta... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Resolve profiling from absent, off, dynamic and always-on trace configurations")
expect(data_observation_profiling_enabled_v1(None)).to_equal(false)
expect(data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Off)))).to_equal(false)
expect(data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Dynamic)))).to_equal(true)
expect(data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.AlwaysOn)))).to_equal(true)
step("Drive a map's profiling switch from the configuration and count lookups")
var map = sited_map(true)
map.set_profiling(data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Off))))
for i in 0..3:
    map.get(i)
expect(map.observed_lookups).to_equal(0)  # oracle: profiling is off, so the three lookups are not counted
map.set_profiling(data_observation_profiling_enabled_v1(Some(config(TraceInstrumentationV1.Dynamic))))
for i in 0..3:
    map.get(i)
expect(map.observed_lookups).to_equal(3)  # oracle: profiling is on, so the three lookups are counted
map.set_profiling(data_observation_profiling_enabled_v1(None))
map.get(0)
expect(map.observed_lookups).to_equal(3)  # oracle: a missing configuration turns profiling off, so the counter stays at three
```

</details>

#### derives the switch from the aspect-dynload observer extension

- Resolve profiling from default, dynamic, off and mismatched-schema aspect extensions
   - Expected: data_observation_profiling_from_aspect_v1(AspectParamsV1.defaults()) is false
   - Expected: data_observation_profiling_from_aspect_v1(params_with("dynamic", TRACE_CONFIG_SCHEMA_HASH_V1)) is true
   - Expected: data_observation_profiling_from_aspect_v1(params_with("off", TRACE_CONFIG_SCHEMA_HASH_V1)) is false
   - Expected: data_observation_profiling_from_aspect_v1(params_with("dynamic", "not-the-schema-hash")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Resolve profiling from default, dynamic, off and mismatched-schema aspect extensions")
expect(data_observation_profiling_from_aspect_v1(AspectParamsV1.defaults())).to_equal(false)
expect(data_observation_profiling_from_aspect_v1(params_with("dynamic", TRACE_CONFIG_SCHEMA_HASH_V1))).to_equal(true)
expect(data_observation_profiling_from_aspect_v1(params_with("off", TRACE_CONFIG_SCHEMA_HASH_V1))).to_equal(false)
expect(data_observation_profiling_from_aspect_v1(params_with("dynamic", "not-the-schema-hash"))).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `177110933685bf307b2bd904821b646cede8fb85952234bdf7543214ff3328ce`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `177110933685bf307b2bd904821b646cede8fb85952234bdf7543214ff3328ce`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `177110933685bf307b2bd904821b646cede8fb85952234bdf7543214ff3328ce`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl
mirror: doc/06_spec/01_unit/lib/collections/adaptive_trace_observation_v1_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl:106:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'runs no counter and no lookup-driven switch when profiling is off' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl:142:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'publishes the lookup window, size and representation as valid observation records' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_trace_observation_v1_spec.spl:178:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'feeds a DataObservationAggregatorV1 through the sink port and drains the same counts' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/collections/adaptive_trace_observation_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
