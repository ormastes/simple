# adaptive_generic_collections_spec

> Executable contract of the generic adaptive containers `AdaptiveMap<K, V>` and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_generic_collections_spec

Executable contract of the generic adaptive containers `AdaptiveMap<K, V>` and

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_collections_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract of the generic adaptive containers `AdaptiveMap<K, V>` and
`AdaptiveSet<T>` for integer keys: hash-probe capture per site, rejection of
impossible workload feedback, a source `@collection_algorithm` attribute applied
to one instance, value preservation and one key order across linear, hash and
ordered storage, lazy hash-table allocation, nil optional payloads, and
admitted per-site load choosing hash storage. It is written for the
adaptive-collection maintainers who own
`src/lib/nogc_sync_mut/src/collections/adaptive_map.spl` and `adaptive_set.spl`.
Requirements: REQ-PSC-002, REQ-PSC-003, REQ-PSC-004, REQ-PSC-005, REQ-PSC-007.
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_collections_spec.spl
Scenarios build containers with an explicit `AdaptiveSetProfile` so promotion
thresholds are small and deterministic, then drive lookups, inserts and
`set_attribute` switches and read back the selected algorithm.
## Compatibility and limitations
The spec carries the in-development tag: it tracks the merge fallout recorded in
doc/08_tracking/bug/pr1870_pr1830_unreviewed_merge_fallout_2026-09-28.md and is
skipped in whole-suite runs. Only integer keys are exercised here; text keys
live in the sibling text set and text map specs. The capture scenario needs the
collection capture externs of the runner.
## Verification guidance and troubleshooting
A wrong selected algorithm means a promotion threshold or an attribute switch
changed behaviour. A lost or reordered entry after a switch means a
representation did not preserve map semantics. A non-zero hash capacity outside
hash storage means idle memory is no longer released. A missing capture metric
means the hash probe counters are not reaching the capture session.

## Scenarios

### generic adaptive collections

#### captures hash probes for integer-key maps and delegated sets

- Open a capture session and fill a hash-attributed map and set with sited lookups
- Finish the capture and verify the hash probe and collision metrics of both sites
   - Expected: map_value equals `value`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Open a capture session and fill a hash-attributed map and set with sited lookups")
expect(collection_capture_begin("x86_64-v3")).to_be(true)
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
val map_site = "ast://generic/capture-map#stable"
val set_site = "ast://generic/capture-set#stable"
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(policy, map_site, "x86_64-v3")
map.set_attribute(AdaptiveSetAttribute.Hash)
val map_inserted = map.put(7, "value")
val map_value = map.get(7) ?? ""
val map_miss = map.contains_key(8)
var set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(policy, set_site, "x86_64-v3")
set.set_attribute(AdaptiveSetAttribute.Hash)
val set_inserted = set.insert(11)
val set_hit = set.contains(11)
val set_miss = set.contains(12)
step("Finish the capture and verify the hash probe and collision metrics of both sites")
val body = collection_capture_finish() ?? ""
expect(map_inserted).to_be(true)
expect(map_value).to_equal("value")
expect(map_miss).to_be(false)
expect(set_inserted).to_be(true)
expect(set_hit).to_be(true)
expect(set_miss).to_be(false)
expect(generic_capture_metric(body, map_site, "hash_probe_count")).to_be_greater_than(0)
expect(generic_capture_metric(body, set_site, "hash_probe_count")).to_be_greater_than(0)
expect(generic_capture_metric(body, map_site, "hash_collision_count")).to_be_greater_than(-1)
expect(generic_capture_metric(body, set_site, "hash_collision_count")).to_be_greater_than(-1)
```

</details>

#### rejects impossible single-sample workload feedback for a typed map

- Build a typed map and a single-sample profile whose hits and misses cannot add up to its lookups
- Verify the impossible profile is refused and the map keeps linear storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Build a typed map and a single-sample profile whose hits and misses cannot add up to its lookups")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, "ast://generic/invalid#stable", "x86_64-v3"
)
val invalid = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/invalid#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 64, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 10
)
step("Verify the impossible profile is refused and the map keeps linear storage")
expect(map.apply_workload_profile(invalid)).to_be(false)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### applies a source attribute to one typed generic set instance

- Declare an ordered source attribute on one generic set and leave a second set unattributed
- Verify only the attributed set switches to ordered storage and sorts its snapshot
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: chosen.snapshot_values() equals `[1, 4]`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Declare an ordered source attribute on one generic set and leave a second set unattributed")
@collection_algorithm("ordered")
var chosen: AdaptiveSet<i64> = AdaptiveSet.new()
var other: AdaptiveSet<i64> = AdaptiveSet.new()
expect(chosen.insert(4)).to_be(true)
expect(chosen.insert(1)).to_be(true)
expect(other.insert(4)).to_be(true)
step("Verify only the attributed set switches to ordered storage and sorts its snapshot")
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(chosen.snapshot_values()).to_equal([1, 4])
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### preserves integer-key map values across linear, hash, and ordered storage

- Fill an integer-key map and let lookups promote it from linear to hash storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: map.get(3) ?? "" equals `three`
   - Expected: map.get(1) ?? "" equals `one`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Switch the same map to ordered and back to linear storage while updating and removing keys
   - Expected: map.keys() equals `[1, 3]`
   - Expected: map.get(3) ?? "" equals `updated`
   - Expected: map.remove(1) ?? "" equals `one`
   - Expected: map.len() equals `1)  # oracle: three and one were put, then key 1 was removed, leaving key 3 only`
   - Expected: map.get(3) ?? "" equals `updated`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Fill an integer-key map and let lookups promote it from linear to hash storage")
val policy = AdaptiveSetProfile(
    linear_size_limit: 2, lookup_promotion_count: 2, allow_hash: true
)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_profile(policy)
expect(map.put(3, "three")).to_be(true)
expect(map.put(1, "one")).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(map.get(3) ?? "").to_equal("three")
expect(map.get(1) ?? "").to_equal("one")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(map.put(3, "updated")).to_be(false)
step("Switch the same map to ordered and back to linear storage while updating and removing keys")
map.set_attribute(AdaptiveSetAttribute.Ordered)
expect(map.keys()).to_equal([1, 3])
expect(map.get(3) ?? "").to_equal("updated")
expect(map.remove(1) ?? "").to_equal("one")
expect(map.len()).to_equal(1)  # oracle: three and one were put, then key 1 was removed, leaving key 3 only
map.set_attribute(AdaptiveSetAttribute.Linear)
expect(map.get(3) ?? "").to_equal("updated")
```

</details>

#### uses one key order for every generic map representation

- Insert integer keys out of order into one map
- Verify every representation lists the same ascending keys and entries
   - Expected: map.keys() equals `[-5, 0, 3, 17]`
   - Expected: entries.len() equals `4)  # oracle: four distinct keys (17, -5, 3, 0) were put`
   - Expected: entries[0].key equals `-5)  # oracle: -5 is the smallest of the four keys, so it sorts first`
   - Expected: entries[1].key equals `0)  # oracle: 0 is the second smallest key`
   - Expected: entries[2].key equals `3)  # oracle: 3 is the third smallest key`
   - Expected: entries[3].key equals `17)  # oracle: 17 is the largest key, so it sorts last`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert integer keys out of order into one map")
var map: AdaptiveMap<i64, text> = AdaptiveMap.new()
expect(map.put(17, "seventeen")).to_be(true)
expect(map.put(-5, "minus five")).to_be(true)
expect(map.put(3, "three")).to_be(true)
expect(map.put(0, "zero")).to_be(true)
step("Verify every representation lists the same ascending keys and entries")
for algorithm in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    map.set_attribute(algorithm)
    expect(map.keys()).to_equal([-5, 0, 3, 17])
    val entries = map.entries()
    expect(entries.len()).to_equal(4)  # oracle: four distinct keys (17, -5, 3, 0) were put
    expect(entries[0].key).to_equal(-5)  # oracle: -5 is the smallest of the four keys, so it sorts first
    expect(entries[1].key).to_equal(0)  # oracle: 0 is the second smallest key
    expect(entries[2].key).to_equal(3)  # oracle: 3 is the third smallest key
    expect(entries[3].key).to_equal(17)  # oracle: 17 is the largest key, so it sorts last
```

</details>

#### keeps zero idle hash capacity outside hash storage and allocates lazily

- Read the hash table capacity of a fresh map and after selecting hash storage
   - Expected: map.hash_entries.capacity equals `0)  # oracle: a fresh map in linear storage holds no hash table`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.hash_entries.capacity equals `0)  # oracle: selecting hash storage allocates nothing until a key is put`
- Insert the first key and verify the table is allocated lazily
   - Expected: map.hash_entries.capacity equals `16)  # oracle: the first put allocates the initial 16-slot hash table`
- Leave hash storage and verify the table is released
   - Expected: map.hash_entries.capacity equals `0)  # oracle: ordered storage releases the hash table`
   - Expected: map.hash_entries.capacity equals `0)  # oracle: linear storage releases the hash table`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Read the hash table capacity of a fresh map and after selecting hash storage")
var map: AdaptiveMap<i64, text> = AdaptiveMap.new()
expect(map.hash_entries.capacity).to_equal(0)  # oracle: a fresh map in linear storage holds no hash table
map.set_attribute(AdaptiveSetAttribute.Hash)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(map.hash_entries.capacity).to_equal(0)  # oracle: selecting hash storage allocates nothing until a key is put
step("Insert the first key and verify the table is allocated lazily")
expect(map.put(1, "one")).to_be(true)
expect(map.hash_entries.capacity).to_equal(16)  # oracle: the first put allocates the initial 16-slot hash table
step("Leave hash storage and verify the table is released")
map.set_attribute(AdaptiveSetAttribute.Ordered)
expect(map.hash_entries.capacity).to_equal(0)  # oracle: ordered storage releases the hash table
map.set_attribute(AdaptiveSetAttribute.Linear)
expect(map.hash_entries.capacity).to_equal(0)  # oracle: linear storage releases the hash table
```

</details>

#### tracks a key independently of a nil optional payload

- Store a key whose optional value is nil and look it up
   - Expected: map.observation().hits equals `hits_before + 1`
   - Expected: map.linear_lookup_comparisons() equals `1)  # oracle: the single entry is found on the first comparison`
- Switch the map through every representation and verify the nil-valued key stays present
   - Expected: map.len() equals `1)  # oracle: exactly one key was put`
   - Expected: entries.len() equals `1)  # oracle: exactly one key was put`
   - Expected: entries[0].key equals `7)  # oracle: the only key put is 7`
- Remove the key and verify the map is empty
   - Expected: map.len() equals `0)  # oracle: the only key was removed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Store a key whose optional value is nil and look it up")
var map: AdaptiveMap<i64, text?> = AdaptiveMap.new()
expect(map.put(7, nil)).to_be(true)
val hits_before = map.observation().hits
map.get(7)
expect(map.observation().hits).to_equal(hits_before + 1)
expect(map.linear_lookup_comparisons()).to_equal(1)  # oracle: the single entry is found on the first comparison
step("Switch the map through every representation and verify the nil-valued key stays present")
for algorithm in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    map.set_attribute(algorithm)
    expect(map.contains_key(7)).to_be(true)
    expect(map.contains_key(8)).to_be(false)
    expect(map.len()).to_equal(1)  # oracle: exactly one key was put
    val entries = map.entries()
    expect(entries.len()).to_equal(1)  # oracle: exactly one key was put
    expect(entries[0].key).to_equal(7)  # oracle: the only key put is 7
    expect(entries[0].value == nil).to_be(true)
step("Remove the key and verify the map is empty")
map.remove(7)
expect(map.contains_key(7)).to_be(false)
expect(map.len()).to_equal(0)  # oracle: the only key was removed
```

</details>

#### lets admitted per-site load choose hash for an integer-key set

- Build a sited integer-key set and a hot admitted profile for the same site and target
- Apply the profile and verify the set starts in hash storage
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Switch to ordered storage and verify the sorted snapshot after a removal
   - Expected: set.snapshot_values() equals `[2, 8]`
   - Expected: set.snapshot_values() equals `[8]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build a sited integer-key set and a hot admitted profile for the same site and target")
val policy = AdaptiveSetProfile(
    linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true
)
var set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(
    policy, "ast://generic/set#stable", "x86_64-v3"
)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/set#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 64, lookup_count_p95: 100,
    hit_count_p95: 50, miss_count_p95: 50
)
step("Apply the profile and verify the set starts in hash storage")
expect(set.apply_workload_profile(prior)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.insert(8)).to_be(true)
expect(set.insert(2)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.contains(8)).to_be(true)
expect(set.contains(9)).to_be(false)
step("Switch to ordered storage and verify the sorted snapshot after a removal")
set.set_attribute(AdaptiveSetAttribute.Ordered)
expect(set.snapshot_values()).to_equal([2, 8])
expect(set.remove(2)).to_be(true)
expect(set.snapshot_values()).to_equal([8])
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

- `REQ-PSC-002`
- `REQ-PSC-003`
- `REQ-PSC-004`
- `REQ-PSC-005`
- `REQ-PSC-007.`
- `REQ-PSC-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8cc65c452cc1d46ebb1ff3bc53ce9da30a0419183369a41442366c01e532debf`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8cc65c452cc1d46ebb1ff3bc53ce9da30a0419183369a41442366c01e532debf`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8cc65c452cc1d46ebb1ff3bc53ce9da30a0419183369a41442366c01e532debf`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_collections_spec.spl
mirror: src/collections/adaptive_generic_collections_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=55 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_generic_collections_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
src/collections/adaptive_generic_collections_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_generic_collections_spec.spl:86:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects impossible single-sample workload feedback for a typed map' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_generic_collections_spec.spl:102:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'applies a source attribute to one typed generic set instance' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_generic_collections_spec.spl:116:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves integer-key map values across linear, hash, and ordered storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
