# adaptive_text_map_spec

> `AdaptiveTextMap` is a text-keyed map whose physical storage is linear, hash

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_text_map_spec

`AdaptiveTextMap` is a text-keyed map whose physical storage is linear, hash

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_map_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
`AdaptiveTextMap` is a text-keyed map whose physical storage is linear, hash
or ordered (AVL), chosen per instance by an attribute, a measured workload
profile, or live collision counters. These scenarios show that every storage
answers lookups, presence and removal the same way, including an empty stored
value, and that profile feedback switches only the map it names. Readers are
standard-library and compiler authors who choose a container algorithm.
Category: Library.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_map_spec.spl
## Compatibility and limitations
Interpreter lane. Hash bucket counts are the text map's small default, so two
short keys can collide on purpose (see the first scenario).
## Verification guidance and troubleshooting
A presence mismatch between storages means a storage-specific lookup path
disagrees with the logical map; compare `contains_key` with `get` for the key.
## Lifecycle links
Research: doc/01_research/local/profile_switchable_container_algorithms_2026-10-03.md
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Architecture: doc/04_architecture/compiler/profile_switchable_container_algorithms.md
Design: doc/05_design/compiler/profile_switchable_container_algorithms.md
Requirements: doc/02_requirements/feature/profile_switchable_container_algorithms.md

## Scenarios

### AdaptiveTextMap per-container algorithms

#### keeps values when current-run hash collisions select ordered storage

- Start an auto map that promotes to hash after one entry
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Look up a colliding absent key so live collisions select ordered storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
- Read the stored value back and clear the map
   - Expected: map.get("alpha") equals `Some("value")`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Start an auto map that promotes to hash after one entry")
val policy = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true)
var map = AdaptiveTextMap.with_profile(policy)
expect(map.put("alpha", "value")).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
step("Look up a colliding absent key so live collisions select ordered storage")
# alpha and e share one bucket in the three-bucket text map.
expect(map.get("e")).to_be_nil()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
step("Read the stored value back and clear the map")
expect(map.get("alpha")).to_equal(Some("value"))
map.clear()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### preserves payloads when a no-hash profile selects ordered storage

- Build a site map whose policy forbids hash storage
- Apply a hot measured profile for the same site
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
- Read the payload back and clear the map
   - Expected: map.get("alpha") equals `Some("value")`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build a site map whose policy forbids hash storage")
val policy = AdaptiveSetProfile(linear_size_limit: 2, lookup_promotion_count: 32, allow_hash: false)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://map/no-hash#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 3, lookup_count_p95: 40,
    hit_count_p95: 30, miss_count_p95: 10
)
var map = AdaptiveTextMap.with_site_and_target(policy, prior.site_id, prior.target_profile_id)
expect(map.put("alpha", "value")).to_be(true)
step("Apply a hot measured profile for the same site")
expect(map.apply_workload_profile(prior)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
step("Read the payload back and clear the map")
expect(map.get("alpha")).to_equal(Some("value"))
map.clear()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### keeps map payloads when measured collisions select ordered auto storage

- Apply a profile whose hash collision rate is high
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.get("alpha") equals `Some("value")`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
- Show that a forced linear attribute ignores the same profile
   - Expected: forced.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Apply a profile whose hash collision rate is high")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://map/collision#stable", target_profile_id: "x86_64-v3",
    sample_count: 2, size_p95: 20, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20,
    hash_probe_count_p95: 100, hash_collision_count_p95: 40
)
var map = AdaptiveTextMap.with_site_and_target(policy, prior.site_id, prior.target_profile_id)
expect(map.put("alpha", "value")).to_be(true)
expect(map.apply_workload_profile(prior)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.get("alpha")).to_equal(Some("value"))
map.clear()
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
step("Show that a forced linear attribute ignores the same profile")
var forced = AdaptiveTextMap.with_attribute(
    policy, prior.site_id, prior.target_profile_id, AdaptiveSetAttribute.Linear)
expect(forced.apply_workload_profile(prior)).to_be(false)
expect(forced.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### rejects impossible single-sample workload feedback

- Offer a single sample whose hits and misses exceed its lookups
- Check that the map keeps its linear storage
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Offer a single sample whose hits and misses exceed its lookups")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
var map = AdaptiveTextMap.with_site_and_target(policy, "ast://map/invalid#stable", "x86_64-v3")
val invalid = AdaptiveSetWorkloadProfile(
    site_id: "ast://map/invalid#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 64, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 10
)
step("Check that the map keeps its linear storage")
expect(map.apply_workload_profile(invalid)).to_be(false)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### changes only one map and preserves values through three representations

- Grow one of two maps past its linear limit
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
- Force ordered storage and update, remove and list keys
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: selected.remove("m") ?? "" equals `middle`
   - Expected: selected.get("q") ?? "" equals `updated`
   - Expected: selected.keys() equals `["a", "q", "z"]`
- Force linear storage and read both maps back
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: selected.get("a") ?? "" equals `first`
   - Expected: other.get("m") ?? "" equals `other`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Grow one of two maps past its linear limit")
val policy = AdaptiveSetProfile(
    linear_size_limit: 2, lookup_promotion_count: 100, allow_hash: true
)
var selected = AdaptiveTextMap.with_profile(policy)
var other = AdaptiveTextMap.with_profile(policy)
expect(selected.put("m", "middle")).to_be(true)
expect(selected.put("a", "first")).to_be(true)
expect(other.put("m", "other")).to_be(true)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(selected.put("z", "last")).to_be(true)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
step("Force ordered storage and update, remove and list keys")
selected.set_attribute(AdaptiveSetAttribute.Ordered)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(selected.put("q", "successor")).to_be(true)
expect(selected.put("q", "updated")).to_be(false)
expect(selected.remove("m") ?? "").to_equal("middle")
expect(selected.get("q") ?? "").to_equal("updated")
expect(selected.keys()).to_equal(["a", "q", "z"])
step("Force linear storage and read both maps back")
selected.set_attribute(AdaptiveSetAttribute.Linear)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(selected.get("a") ?? "").to_equal("first")
expect(other.get("m") ?? "").to_equal("other")
```

</details>

#### distinguishes an empty stored value from an absent key

- Store an empty text value
- Check that the empty value is present, readable and removable
   - Expected: map.get("empty") ?? "missing" equals ``
   - Expected: map.remove("empty") ?? "missing" equals ``
   - Expected: map.len() equals `0)  # oracle: the only key was removed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Store an empty text value")
var map = AdaptiveTextMap.new()
expect(map.put("empty", "")).to_be(true)
step("Check that the empty value is present, readable and removable")
expect(map.contains_key("empty")).to_be(true)
expect(map.get("empty") ?? "missing").to_equal("")
expect(map.remove("empty") ?? "missing").to_equal("")
expect(map.contains_key("empty")).to_be(false)
expect(map.len()).to_equal(0)  # oracle: the only key was removed
```

</details>

#### answers presence and removal the same way in every storage and capture mode

- For each forced storage, with and without a capture site, store a value and an empty value
   - Expected: map.selected_algorithm() equals `algorithms[index]`
- Check presence of both keys and absence of a third
- Remove an absent key, then both stored keys
   - Expected: map.len() equals `2)  # oracle: "a" and "b" stored; removing an absent key changes nothing`
   - Expected: map.remove("a") ?? "missing" equals `first`
   - Expected: map.get("b") ?? "missing" equals ``
   - Expected: map.remove("b") ?? "missing" equals ``
   - Expected: map.len() equals `0)  # oracle: both stored keys were removed`
   - Expected: map.observation().hits equals `3)  # oracle: contains a, contains b, get b`
   - Expected: map.observation().misses equals `2)  # oracle: contains zz, get zz`
   - Expected: map.selected_algorithm() equals `algorithms[index]`
- Read through an auto map that promoted itself to hash storage
   - Expected: auto_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: auto_map.get("alpha") ?? "missing" equals `value`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
val policy = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true)
val attributes = [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]
val algorithms = [AdaptiveSetAlgorithm.Linear, AdaptiveSetAlgorithm.Hash, AdaptiveSetAlgorithm.Ordered]
step("For each forced storage, with and without a capture site, store a value and an empty value")
var index = 0
while index < attributes.len():
    for site in ["", "ast://map/presence#stable"]:
        var map = AdaptiveTextMap.with_attribute(policy, site, "x86_64-v3", attributes[index])
        expect(map.selected_algorithm()).to_equal(algorithms[index])
        expect(map.put("a", "first")).to_be(true)
        expect(map.put("b", "")).to_be(true)
        step("Check presence of both keys and absence of a third")
        expect(map.contains_key("a")).to_be(true)
        expect(map.contains_key("b")).to_be(true)
        expect(map.contains_key("zz")).to_be(false)
        expect(map.get("zz").is_none()).to_be(true)
        step("Remove an absent key, then both stored keys")
        expect(map.remove("zz").is_none()).to_be(true)
        expect(map.len()).to_equal(2)  # oracle: "a" and "b" stored; removing an absent key changes nothing
        expect(map.remove("a") ?? "missing").to_equal("first")
        expect(map.get("b") ?? "missing").to_equal("")
        expect(map.remove("b") ?? "missing").to_equal("")
        expect(map.len()).to_equal(0)  # oracle: both stored keys were removed
        expect(map.observation().hits).to_equal(3)  # oracle: contains a, contains b, get b
        expect(map.observation().misses).to_equal(2)  # oracle: contains zz, get zz
        expect(map.selected_algorithm()).to_equal(algorithms[index])
    index = index + 1
step("Read through an auto map that promoted itself to hash storage")
var auto_map = AdaptiveTextMap.with_profile(policy)
expect(auto_map.put("alpha", "value")).to_be(true)
expect(auto_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(auto_map.contains_key("alpha")).to_be(true)
expect(auto_map.get("alpha") ?? "missing").to_equal("value")
```

</details>

#### returns the same sorted entry snapshot from each physical map

- Insert three keys out of order
- Read the entry snapshot under each forced storage
   - Expected: entries.len() equals `3)  # oracle: three keys were inserted`
   - Expected: entries[0].key equals `a`
   - Expected: entries[0].value equals `first`
   - Expected: entries[1].key equals `m`
   - Expected: entries[1].value equals `middle`
   - Expected: entries[2].key equals `z`
   - Expected: entries[2].value equals `last`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert three keys out of order")
var map = AdaptiveTextMap.new()
map.put("z", "last")
map.put("a", "first")
map.put("m", "middle")
step("Read the entry snapshot under each forced storage")
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    map.set_attribute(attribute)
    val entries = map.entries()
    expect(entries.len()).to_equal(3)  # oracle: three keys were inserted
    expect(entries[0].key).to_equal("a")
    expect(entries[0].value).to_equal("first")
    expect(entries[1].key).to_equal("m")
    expect(entries[1].value).to_equal("middle")
    expect(entries[2].key).to_equal("z")
    expect(entries[2].value).to_equal("last")
```

</details>

#### applies matching prior load to automatic storage before the first insertion

- Apply a hot prior to an empty site map
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Insert, clear and read the observation counters
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.observation().lookups equals `0)  # oracle: no lookup was made`
   - Expected: map.len() equals `0)  # oracle: clear empties the map`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.observation().peak_size equals `1)  # oracle: one key was inserted before clear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Apply a hot prior to an empty site map")
val policy = AdaptiveSetProfile(
    linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true
)
var map = AdaptiveTextMap.with_site_and_target(
    policy, "ast://map/hot#stable", "x86_64-v3"
)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://map/hot#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 100, lookup_count_p95: 500,
    hit_count_p95: 250, miss_count_p95: 250
)
expect(map.apply_workload_profile(prior)).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
step("Insert, clear and read the observation counters")
expect(map.put("key", "value")).to_be(true)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(map.observation().lookups).to_equal(0)  # oracle: no lookup was made
map.clear()
expect(map.len()).to_equal(0)  # oracle: clear empties the map
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(map.observation().peak_size).to_equal(1)  # oracle: one key was inserted before clear
```

</details>

#### keeps an explicit linear map when prior load is hot

- Force linear storage on a site map
- Offer a hot profile and insert a key
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Force linear storage on a site map")
val policy = AdaptiveSetProfile(
    linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true
)
var map = AdaptiveTextMap.with_attribute(
    policy, "ast://map/forced#stable", "x86_64-v3",
    AdaptiveSetAttribute.Linear
)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://map/forced#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 100, lookup_count_p95: 500,
    hit_count_p95: 250, miss_count_p95: 250
)
step("Offer a hot profile and insert a key")
expect(map.apply_workload_profile(prior)).to_be(false)
map.put("key", "value")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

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

- `REQ-PSC-001`
- `REQ-PSC-002`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a9d9409d2d124bf853f5a3153917b5fbf8366a684968080c7378589a76ac08e2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a9d9409d2d124bf853f5a3153917b5fbf8366a684968080c7378589a76ac08e2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a9d9409d2d124bf853f5a3153917b5fbf8366a684968080c7378589a76ac08e2`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_map_spec.spl
mirror: src/collections/adaptive_text_map_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_text_map_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_text_map_spec.spl:35:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps values when current-run hash collisions select ordered storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_text_map_spec.spl:51:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves payloads when a no-hash profile selects ordered storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_text_map_spec.spl:70:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps map payloads when measured collisions select ordered auto storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
