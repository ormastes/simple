# adaptive_generic_profile_spec

> `AdaptiveMap<K, V>` and `AdaptiveSet<K>` are the generic adaptive containers:

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_generic_profile_spec

`AdaptiveMap<K, V>` and `AdaptiveSet<K>` are the generic adaptive containers:

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_profile_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
`AdaptiveMap<K, V>` and `AdaptiveSet<K>` are the generic adaptive containers:
per instance they hold linear, hash or ordered storage, chosen by an
attribute, a measured workload profile (including paired hash probe and
collision counts) or live collision counters. These scenarios show that auto
storage stays sound for a key without native order, that measured and live
collision feedback moves integer keys to ordered storage without losing
values, and that a present `None` payload counts as a hit. Readers are
standard-library and compiler authors who choose a container algorithm.
Category: Library.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_profile_spec.spl
## Compatibility and limitations
Interpreter lane. The opaque-key fixture relies on the interpreter returning
an extern's array value through an `i64` key (see the fixture comment); it is
not a native-lane fixture.
## Verification guidance and troubleshooting
If the first scenario reports `Ordered` where `Hash` is expected, check its
first two expectations: when the fixture key is natively ordered, ordered
storage is the correct choice and the fixture, not the map, is wrong.
## Lifecycle links
Research: doc/01_research/local/profile_switchable_container_algorithms_2026-10-03.md
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Architecture: doc/04_architecture/compiler/profile_switchable_container_algorithms.md
Design: doc/05_design/compiler/profile_switchable_container_algorithms.md
Requirements: doc/02_requirements/feature/profile_switchable_container_algorithms.md

## Scenarios

### generic adaptive collections consume paired collision feedback

#### keeps auto storage sound when a key has no native order

- Confirm the fixture key has no native order while an integer key does
   - Expected: queried.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: queried.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: queried.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: queried.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: checked.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: removed.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: empty.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: empty.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: empty.get(opaque_key) ?? "" equals `value`
   - Expected: empty.keys() equals `[opaque_key]`
   - Expected: empty_snapshot.len() equals `1)  # oracle: one opaque key was inserted`
   - Expected: empty_snapshot[0].value equals `value`
   - Expected: empty.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: empty.get(7) ?? "" equals `seven`
   - Expected: populated.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: populated.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: populated.get(opaque_key) ?? "" equals `value`
   - Expected: populated.remove(opaque_key) ?? "" equals `value`
   - Expected: populated.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: mixed.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: mixed.keys() equals `[opaque_key, 7]`
   - Expected: mixed_snapshot.len() equals `2)  # oracle: the opaque key and key 7`
   - Expected: mixed_snapshot[0].key equals `opaque_key`
   - Expected: mixed_snapshot[1].key equals `7)  # oracle: insertion order keeps 7 after the opaque key`
   - Expected: entry.value equals `opaque-updated`
   - Expected: entry.value equals `seven`
   - Expected: mixed.remove(opaque_key) ?? "" equals `opaque-updated`
   - Expected: mixed.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: mixed.get(7) ?? "" equals `seven`
   - Expected: two_opaque.keys() equals `[opaque_key, second_opaque_key, 7]`
   - Expected: two_opaque.remove(opaque_key) ?? "" equals `first`
   - Expected: two_opaque.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: two_opaque.remove(second_opaque_key) ?? "" equals `second`
   - Expected: two_opaque.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: two_opaque.get(7) ?? "" equals `seven`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: linear.get(opaque_key) ?? "" equals `value`
   - Expected: linear.keys() equals `[opaque_key]`
   - Expected: linear.keys() equals `[opaque_key, 7]`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: existing.keys() equals `[3, 7, opaque_key]`
   - Expected: existing.keys() equals `[3, 7, opaque_key, 5]`
   - Expected: linear_snapshot.len() equals `4)  # oracle: keys 3, 7, the opaque key and 5`
   - Expected: linear_snapshot[2].value equals `opaque`
   - Expected: existing.keys() equals `[3, 7, opaque_key, 5]`
   - Expected: hash_snapshot.len() equals `4)  # oracle: keys 3, 7, the opaque key and 5`
   - Expected: hash_snapshot[2].value equals `opaque`
   - Expected: existing.remove(opaque_key) ?? "" equals `opaque`
   - Expected: existing.keys() equals `[3, 5, 7]`
   - Expected: fallback_set.snapshot_values() equals `[7, opaque_key, 3]`
   - Expected: fallback_set.snapshot_values() equals `[7, opaque_key, 3]`
   - Expected: fallback_set.snapshot_values() equals `[3, 7]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 138 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Confirm the fixture key has no native order while an integer key does")
val opaque_key = opaque_key_for(65)
expect(ordered_key_native_usable(7)).to_be(true)
expect(ordered_key_native_usable(opaque_key)).to_be(false)
val policy = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/opaque#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 10, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20,
    hash_probe_count_p95: 100, hash_collision_count_p95: 40
)
var queried: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(queried.apply_workload_profile(prior)).to_be(true)
expect(queried.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(queried.get(opaque_key) == nil).to_be(true)
expect(queried.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
queried.clear()
expect(queried.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(queried.put(7, "supported")).to_be(true)
expect(queried.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
var checked: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(checked.apply_workload_profile(prior)).to_be(true)
expect(checked.contains_key(opaque_key)).to_be(false)
expect(checked.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
var removed: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(removed.apply_workload_profile(prior)).to_be(true)
expect(removed.remove(opaque_key) == nil).to_be(true)
expect(removed.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
var empty: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(empty.apply_workload_profile(prior)).to_be(true)
expect(empty.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(empty.put(opaque_key, "value")).to_be(true)
expect(empty.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(empty.get(opaque_key) ?? "").to_equal("value")
expect(empty.keys()).to_equal([opaque_key])
val empty_snapshot = empty.entries()
expect(empty_snapshot.len()).to_equal(1)  # oracle: one opaque key was inserted
expect(empty_snapshot[0].value).to_equal("value")
empty.clear()
expect(empty.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(empty.put(7, "seven")).to_be(true)
expect(empty.get(7) ?? "").to_equal("seven")
var populated: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(populated.put(opaque_key, "value")).to_be(true)
expect(populated.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(populated.apply_workload_profile(prior)).to_be(true)
expect(populated.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(populated.get(opaque_key) ?? "").to_equal("value")
expect(populated.remove(opaque_key) ?? "").to_equal("value")
expect(populated.put(7, "seven")).to_be(true)
expect(populated.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
var mixed: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(mixed.put(opaque_key, "opaque")).to_be(true)
expect(mixed.put(7, "seven")).to_be(true)
expect(mixed.apply_workload_profile(prior)).to_be(true)
expect(mixed.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(mixed.put(opaque_key, "opaque-updated")).to_be(false)
expect(mixed.keys()).to_equal([opaque_key, 7])
val mixed_snapshot = mixed.entries()
expect(mixed_snapshot.len()).to_equal(2)  # oracle: the opaque key and key 7
expect(mixed_snapshot[0].key).to_equal(opaque_key)
expect(mixed_snapshot[1].key).to_equal(7)  # oracle: insertion order keeps 7 after the opaque key
var saw_opaque = false
var saw_supported = false
for entry in mixed_snapshot:
    if entry.key == opaque_key:
        expect(entry.value).to_equal("opaque-updated")
        saw_opaque = true
    elif entry.key == 7:
        expect(entry.value).to_equal("seven")
        saw_supported = true
expect(saw_opaque).to_be(true)
expect(saw_supported).to_be(true)
expect(mixed.remove(opaque_key) ?? "").to_equal("opaque-updated")
expect(mixed.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(mixed.get(7) ?? "").to_equal("seven")
val second_opaque_key = opaque_key_for(66)
var two_opaque: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(two_opaque.put(opaque_key, "first")).to_be(true)
expect(two_opaque.put(second_opaque_key, "second")).to_be(true)
expect(two_opaque.put(7, "seven")).to_be(true)
expect(two_opaque.apply_workload_profile(prior)).to_be(true)
expect(two_opaque.keys()).to_equal([opaque_key, second_opaque_key, 7])
expect(two_opaque.remove(opaque_key) ?? "").to_equal("first")
expect(two_opaque.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(two_opaque.remove(second_opaque_key) ?? "").to_equal("second")
expect(two_opaque.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(two_opaque.get(7) ?? "").to_equal("seven")
val no_hash = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: false)
var linear: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    no_hash, prior.site_id, prior.target_profile_id)
expect(linear.apply_workload_profile(prior)).to_be(true)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.put(opaque_key, "value")).to_be(true)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(linear.get(opaque_key) ?? "").to_equal("value")
expect(linear.keys()).to_equal([opaque_key])
expect(linear.put(7, "seven")).to_be(true)
expect(linear.keys()).to_equal([opaque_key, 7])
linear.clear()
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.put(7, "seven")).to_be(true)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
var existing: AdaptiveMap<i64, text> = AdaptiveMap.with_profile(policy)
expect(existing.put(7, "seven")).to_be(true)
expect(existing.put(3, "three")).to_be(true)
expect(existing.put(opaque_key, "opaque")).to_be(true)
expect(existing.keys()).to_equal([3, 7, opaque_key])
expect(existing.put(5, "five")).to_be(true)
existing.set_attribute(AdaptiveSetAttribute.Linear)
expect(existing.keys()).to_equal([3, 7, opaque_key, 5])
val linear_snapshot = existing.entries()
expect(linear_snapshot.len()).to_equal(4)  # oracle: keys 3, 7, the opaque key and 5
expect(linear_snapshot[2].value).to_equal("opaque")
existing.set_attribute(AdaptiveSetAttribute.Hash)
expect(existing.keys()).to_equal([3, 7, opaque_key, 5])
val hash_snapshot = existing.entries()
expect(hash_snapshot.len()).to_equal(4)  # oracle: keys 3, 7, the opaque key and 5
expect(hash_snapshot[2].value).to_equal("opaque")
expect(existing.remove(opaque_key) ?? "").to_equal("opaque")
expect(existing.keys()).to_equal([3, 5, 7])
var fallback_set: AdaptiveSet<i64> = AdaptiveSet.with_profile(policy)
expect(fallback_set.insert(7)).to_be(true)
expect(fallback_set.insert(opaque_key)).to_be(true)
expect(fallback_set.insert(3)).to_be(true)
expect(fallback_set.snapshot_values()).to_equal([7, opaque_key, 3])
fallback_set.set_attribute(AdaptiveSetAttribute.Linear)
expect(fallback_set.snapshot_values()).to_equal([7, opaque_key, 3])
expect(fallback_set.remove(opaque_key)).to_be(true)
expect(fallback_set.snapshot_values()).to_equal([3, 7])
```

</details>

#### moves auto integer-key map and set after live hash collisions

- Drive many missing-key probes through hash storage until live collisions move it to ordered storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.get(0) ?? "" equals `zero`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Drive many missing-key probes through hash storage until live collisions move it to ordered storage")
val policy = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_profile(policy)
var set: AdaptiveSet<i64> = AdaptiveSet.with_profile(policy)
expect(map.put(0, "zero")).to_be(true)
expect(set.insert(0)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
for candidate in 1..257:
    if map.selected_algorithm() == AdaptiveSetAlgorithm.Hash:
        map.contains_key(candidate as i64)
    if set.selected_algorithm() == AdaptiveSetAlgorithm.Hash:
        set.contains(candidate as i64)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.get(0) ?? "").to_equal("zero")
expect(set.contains(0)).to_be(true)
map.clear()
set.clear()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### counts a present nil payload as a lookup hit in every storage

- Store a None payload and read it in linear, hash and ordered storage
   - Expected: map.observation().hits equals `2)  # oracle: contains_key and get both hit key 7`
   - Expected: map.observation().misses equals `0)  # oracle: no absent key was probed`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.observation().hits equals `3)  # oracle: one more hit after the hash switch`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.observation().hits equals `4)  # oracle: one more hit after the ordered switch`
   - Expected: map.observation().misses equals `0)  # oracle: no absent key was probed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Store a None payload and read it in linear, hash and ordered storage")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var map: AdaptiveMap<i64, text?> = AdaptiveMap.with_profile(policy)
expect(map.put(7, nil)).to_be(true)
expect(map.contains_key(7)).to_be(true)
map.get(7)
expect(map.observation().hits).to_equal(2)  # oracle: contains_key and get both hit key 7
expect(map.observation().misses).to_equal(0)  # oracle: no absent key was probed
map.set_attribute(AdaptiveSetAttribute.Hash)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
map.get(7)
expect(map.observation().hits).to_equal(3)  # oracle: one more hit after the hash switch
map.set_attribute(AdaptiveSetAttribute.Ordered)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
map.get(7)
expect(map.observation().hits).to_equal(4)  # oracle: one more hit after the ordered switch
expect(map.observation().misses).to_equal(0)  # oracle: no absent key was probed
```

</details>

#### uses ordered integer-key storage from a hot no-hash profile

- Apply a hot profile to a map and a set whose policy forbids hash storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.get(7) ?? "" equals `seven`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Apply a hot profile to a map and a set whose policy forbids hash storage")
val policy = AdaptiveSetProfile(linear_size_limit: 2, lookup_promotion_count: 32, allow_hash: false)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/no-hash#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 3, lookup_count_p95: 40,
    hit_count_p95: 30, miss_count_p95: 10
)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(map.put(7, "seven")).to_be(true)
expect(map.apply_workload_profile(prior)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.get(7) ?? "").to_equal("seven")
var set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(set.insert(7)).to_be(true)
expect(set.apply_workload_profile(prior)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.contains(7)).to_be(true)
```

</details>

#### moves integer-key map entries to ordered storage without losing values

- Apply a high-collision profile to a map, then to a map forced to hash
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.get(7) ?? "" equals `seven`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: forced.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Apply a high-collision profile to a map, then to a map forced to hash")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/map-collision#stable", target_profile_id: "x86_64-v3",
    sample_count: 2, size_p95: 20, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20,
    hash_probe_count_p95: 100, hash_collision_count_p95: 40
)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(map.put(7, "seven")).to_be(true)
expect(map.apply_workload_profile(prior)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.get(7) ?? "").to_equal("seven")
map.clear()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
var forced: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
forced.set_attribute(AdaptiveSetAttribute.Hash)
expect(forced.apply_workload_profile(prior)).to_be(false)
expect(forced.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### delegates integer-key set feedback to one ordered map backing

- Apply a high-collision profile to a set and use it
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Apply a high-collision profile to a set and use it")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://generic/set-collision#stable", target_profile_id: "x86_64-v3",
    sample_count: 2, size_p95: 20, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20,
    hash_probe_count_p95: 100, hash_collision_count_p95: 40
)
var set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(
    policy, prior.site_id, prior.target_profile_id)
expect(set.insert(7)).to_be(true)
expect(set.apply_workload_profile(prior)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.contains(7)).to_be(true)
expect(set.remove(7)).to_be(true)
set.clear()
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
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

- `REQ-PSC-002`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bee8d70814acaa4e7feb154c2bdf06fa06a95484b12e2c4853b7b249fca59d34`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bee8d70814acaa4e7feb154c2bdf06fa06a95484b12e2c4853b7b249fca59d34`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bee8d70814acaa4e7feb154c2bdf06fa06a95484b12e2c4853b7b249fca59d34`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_profile_spec.spl
mirror: src/collections/adaptive_generic_profile_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_generic_profile_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_generic_profile_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps auto storage sound when a key has no native order' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_generic_profile_spec.spl:197:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'moves auto integer-key map and set after live hash collisions' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_generic_profile_spec.spl:221:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'counts a present nil payload as a lookup hit in every storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
