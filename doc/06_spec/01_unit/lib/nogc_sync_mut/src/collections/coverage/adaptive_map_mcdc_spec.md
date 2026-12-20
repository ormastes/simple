# adaptive_map_mcdc_spec

> AdaptiveMap keeps one physical copy of its entries in linear, hash or ordered

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 24 | 24 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_map_mcdc_spec

AdaptiveMap keeps one physical copy of its entries in linear, hash or ordered

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
AdaptiveMap keeps one physical copy of its entries in linear, hash or ordered
storage and moves between them from the per-instance attribute, a prior workload
profile and live lookup counts. Readers are collection and compiler authors who
rely on the same observable map behaviour after every transition.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_mcdc_spec.spl
## Compatibility and limitations
Combined with the paths and unorderable-key specs, adaptive_map measures 82.5% decisions /
84.1% conditions, below the 95% target. The cap is the panic branches (unknown algorithm name,
hash pinned where disallowed, ordered pin on an unorderable key, inconsistent fallback order,
mismatched embedded workload), which need the expect_panic matcher and are written separately.
## Verification guidance and troubleshooting
A RED scenario names the transition it exercises; compare selected_algorithm
before and after, then check the profile thresholds used by that scenario.

## Scenarios

### Adaptive map construction and declaration attributes

#### starts empty, linear, auto and profiling

- Build maps with new, with_profile and with_profiling
- Verify the initial state of each
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: a.len() equals `0)  # oracle: nothing inserted`
   - Expected: a.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: a.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Build maps with new, with_profile and with_profiling")
val a: AdaptiveMap<i64, i64> = AdaptiveMap.new()
val on: AdaptiveMap<i64, i64> = AdaptiveMap.with_profiling(small(), true)
val off: AdaptiveMap<i64, i64> = AdaptiveMap.with_profiling(small(), false)
step("Verify the initial state of each")
expect(a.len()).to_equal(0)  # oracle: nothing inserted
expect(a.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(a.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(on.profiling_enabled()).to_be(true)
expect(off.profiling_enabled()).to_be(false)
```

</details>

#### applies each attribute name and keeps the contents

- Attribute one map with each of the four algorithm names
- Verify the attribute and the physical algorithm each name selects
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: auto.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: auto.len() equals `3)  # oracle: three entries survive the switch`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Attribute one map with each of the four algorithm names")
val auto = AdaptiveMap.attributed(filled(AdaptiveSetAttribute.Linear, 3), "auto")
val linear = AdaptiveMap.attributed(fresh(), "linear")
val hash = AdaptiveMap.attributed(fresh(), "hash")
val ordered = AdaptiveMap.attributed(fresh(), "ordered")
step("Verify the attribute and the physical algorithm each name selects")
expect(auto.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(auto.len()).to_equal(3)  # oracle: three entries survive the switch
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### binds a site and picks up an installed prior only for that site and target

- Install a prior with heavy lookups for the site and attribute an unbound map at that site
- Attribute a map that already has another site, and one at an unknown site
- Verify only the matching site moved to hash
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: bound.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: unknown.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: after_clear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: bound.observation().site_id equals `ast://am#1`
   - Expected: other.observation().site_id equals `"ast://am#9")  # oracle: an existing site is kept`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install a prior with heavy lookups for the site and attribute an unbound map at that site")
val installed = adaptive_set_install_feedback("t", [prior(40, 1, -1, -1)])
val bound = AdaptiveMap.attributed_at_site(fresh(), "auto", "ast://am#1")
step("Attribute a map that already has another site, and one at an unknown site")
val other = AdaptiveMap.attributed_at_site(AdaptiveMap.with_site_and_target(small(), "ast://am#9", "t"), "auto", "ast://am#1")
val unknown = AdaptiveMap.attributed_at_site(fresh(), "auto", "ast://am#7")
adaptive_set_clear_feedback()
val after_clear = AdaptiveMap.attributed_at_site(fresh(), "linear", "ast://am#1")
step("Verify only the matching site moved to hash")
expect(installed).to_be(true)
expect(bound.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(unknown.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(after_clear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(bound.observation().site_id).to_equal("ast://am#1")
expect(other.observation().site_id).to_equal("ast://am#9")  # oracle: an existing site is kept
```

</details>

#### embeds a prior at construction for auto and ignores it for a pinned algorithm

- Embed a heavy-lookup prior with auto, then with a linear pin
- Verify auto follows the prior and the pin does not
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: pin.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: unbound.observation().target_profile_id equals `"t")  # oracle: empty target is filled from the embedded one`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Embed a heavy-lookup prior with auto, then with a linear pin")
val auto = AdaptiveMap.attributed_with_prior_at_site(sited(), "auto", "ast://am#1", "t", 1, 1, 40, 40, 0, -1, -1)
val pin = AdaptiveMap.attributed_with_prior_at_site(sited(), "linear", "ast://am#1", "t", 1, 1, 40, 40, 0, -1, -1)
val unbound = AdaptiveMap.attributed_with_prior_at_site(fresh(), "auto", "ast://am#1", "t", 1, 1, 40, 40, 0, -1, -1)
step("Verify auto follows the prior and the pin does not")
expect(auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(pin.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(unbound.observation().target_profile_id).to_equal("t")  # oracle: empty target is filled from the embedded one
```

</details>

### Adaptive map lookups

#### answers get and contains_key from every representation with profiling on

- Fill a linear, a hash and an ordered map with keys 0 to 2
- Look up a present and an absent key in each
   - Expected: linear.get(1) equals `Some(10))  # oracle: value stored as key * 10`
   - Expected: hash.get(2) equals `Some(20)`
   - Expected: ordered.get(0) equals `Some(0)`
- Verify counters and the linear comparison count
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: linear.observation().lookups equals `4)  # oracle: two gets and two contains_key calls`
   - Expected: linear.observation().hits equals `2`
   - Expected: linear.observation().misses equals `2`
   - Expected: linear.linear_lookup_comparisons() equals `3)  # oracle: absent key scans all three entries`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Fill a linear, a hash and an ordered map with keys 0 to 2")
var linear = filled(AdaptiveSetAttribute.Linear, 3)
var hash = filled(AdaptiveSetAttribute.Hash, 3)
var ordered = filled(AdaptiveSetAttribute.Ordered, 3)
step("Look up a present and an absent key in each")
expect(linear.get(1)).to_equal(Some(10))  # oracle: value stored as key * 10
expect(linear.get(9).is_none()).to_be(true)
expect(hash.get(2)).to_equal(Some(20))
expect(hash.get(9).is_none()).to_be(true)
expect(ordered.get(0)).to_equal(Some(0))
expect(ordered.get(9).is_none()).to_be(true)
expect(linear.contains_key(1)).to_be(true)
expect(linear.contains_key(9)).to_be(false)
expect(hash.contains_key(1)).to_be(true)
expect(hash.contains_key(9)).to_be(false)
expect(ordered.contains_key(1)).to_be(true)
expect(ordered.contains_key(9)).to_be(false)
step("Verify counters and the linear comparison count")
expect(linear.observation().lookups).to_equal(4)  # oracle: two gets and two contains_key calls
expect(linear.observation().hits).to_equal(2)
expect(linear.observation().misses).to_equal(2)
expect(linear.linear_lookup_comparisons()).to_equal(3)  # oracle: absent key scans all three entries
```

</details>

#### treats a hash pin without a site as a plain probe and a sited one as observed

- Look up in a pinned hash map without a site and in one with a site
- Verify both answer correctly
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: plain.get(1) equals `Some(10)`
   - Expected: bound.get(1) equals `Some(10)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Look up in a pinned hash map without a site and in one with a site")
var plain = filled(AdaptiveSetAttribute.Hash, 3)
var bound = sited()
bound.set_attribute(AdaptiveSetAttribute.Hash)
bound.put(1, 10)
step("Verify both answer correctly")
expect(plain.get(1)).to_equal(Some(10))
expect(plain.contains_key(1)).to_be(true)
expect(bound.get(1)).to_equal(Some(10))
expect(bound.contains_key(2)).to_be(false)
```

</details>

#### runs no counter when profiling is off

- Switch profiling off on a filled map and look up present and absent keys
- Verify answers are unchanged and nothing was counted
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.get(1) equals `Some(10)`
   - Expected: map.observation().lookups equals `0)  # oracle: profiling off records nothing`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Switch profiling off on a filled map and look up present and absent keys")
var map = filled(AdaptiveSetAttribute.Linear, 3)
map.set_profiling(false)
step("Verify answers are unchanged and nothing was counted")
expect(map.get(1)).to_equal(Some(10))
expect(map.get(8).is_none()).to_be(true)
expect(map.contains_key(2)).to_be(true)
expect(map.contains_key(8)).to_be(false)
expect(map.observation().lookups).to_equal(0)  # oracle: profiling off records nothing
```

</details>

#### promotes an auto map to hash after enough lookups

- Fill an auto map with the linear limit and look up four times
- Verify it left linear storage
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: promotion count is 4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Fill an auto map with the linear limit and look up four times")
var map = fresh()
map.put(1, 10)
map.put(2, 20)
for i in 0..4:
    map.contains_key(1)
step("Verify it left linear storage")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: promotion count is 4
```

</details>

### Adaptive map mutation

#### inserts and replaces in every representation

- Put a new key and then the same key again in linear, hash and ordered maps
- Verify the first put is new and the second is a replacement
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: linear.get(1) equals `Some(11)`
   - Expected: hash.get(1) equals `Some(11)`
   - Expected: ordered.get(1) equals `Some(11)`
   - Expected: linear.len() equals `1)  # oracle: replacement does not grow the map`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Put a new key and then the same key again in linear, hash and ordered maps")
var linear = pinned(AdaptiveSetAttribute.Linear)
var hash = pinned(AdaptiveSetAttribute.Hash)
var ordered = pinned(AdaptiveSetAttribute.Ordered)
step("Verify the first put is new and the second is a replacement")
expect(linear.put(1, 10)).to_be(true)
expect(linear.put(1, 11)).to_be(false)
expect(hash.put(1, 10)).to_be(true)
expect(hash.put(1, 11)).to_be(false)
expect(ordered.put(1, 10)).to_be(true)
expect(ordered.put(1, 11)).to_be(false)
expect(linear.get(1)).to_equal(Some(11))
expect(hash.get(1)).to_equal(Some(11))
expect(ordered.get(1)).to_equal(Some(11))
expect(linear.len()).to_equal(1)  # oracle: replacement does not grow the map
```

</details>

#### removes present and absent keys in every representation

- Remove a present then an absent key from each representation
- Verify the removed value, the size, and the absent miss
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: linear.remove(1) equals `Some(10)`
   - Expected: hash.remove(1) equals `Some(10)`
   - Expected: ordered.remove(1) equals `Some(10)`
   - Expected: linear.len() equals `2)  # oracle: three minus one`
   - Expected: hash.len() equals `2`
   - Expected: ordered.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Remove a present then an absent key from each representation")
var linear = filled(AdaptiveSetAttribute.Linear, 3)
var hash = filled(AdaptiveSetAttribute.Hash, 3)
var ordered = filled(AdaptiveSetAttribute.Ordered, 3)
step("Verify the removed value, the size, and the absent miss")
expect(linear.remove(1)).to_equal(Some(10))
expect(linear.remove(9).is_none()).to_be(true)
expect(hash.remove(1)).to_equal(Some(10))
expect(hash.remove(9).is_none()).to_be(true)
expect(ordered.remove(1)).to_equal(Some(10))
expect(ordered.remove(9).is_none()).to_be(true)
expect(linear.len()).to_equal(2)  # oracle: three minus one
expect(hash.len()).to_equal(2)
expect(ordered.len()).to_equal(2)
```

</details>

#### demotes an auto map to linear when it shrinks below half the limit

- Grow an auto map past the limit so it uses hash, then remove down to zero
- Verify the shrink returned it to linear
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: grown equals `AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: map.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Grow an auto map past the limit so it uses hash, then remove down to zero")
var map = fresh()
for i in 0..4:
    map.put(i, i)
val grown = map.selected_algorithm()
for i in 0..4:
    map.remove(i)
step("Verify the shrink returned it to linear")
expect(grown).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(map.len()).to_equal(0)
```

</details>

#### clears a pinned map back to its pinned algorithm

- Fill and clear a hash pin, an ordered pin and an auto map with a hash prior
- Verify each kept its algorithm and is empty
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: live.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: hash.len() equals `0`
   - Expected: ordered.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Fill and clear a hash pin, an ordered pin and an auto map with a hash prior")
var hash = filled(AdaptiveSetAttribute.Hash, 3)
var ordered = filled(AdaptiveSetAttribute.Ordered, 3)
var auto = sited()
auto.apply_workload_profile(prior(40, 1, -1, -1))
auto.put(1, 1)
var live = sited()
live.prefer_ordered_from_live = true
hash.clear()
ordered.clear()
auto.clear()
live.clear()
step("Verify each kept its algorithm and is empty")
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(live.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(hash.len()).to_equal(0)
expect(ordered.len()).to_equal(0)
```

</details>

#### keeps an auto map linear after clear when no preference exists

- Fill an auto map beyond the limit and clear it
- Verify linear storage and zero size
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: map.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Fill an auto map beyond the limit and clear it")
var map = fresh()
for i in 0..4:
    map.put(i, i)
map.clear()
step("Verify linear storage and zero size")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(map.len()).to_equal(0)
```

</details>

### Adaptive map profile and attribute changes

#### reconciles storage when the profile changes

- Change the profile of a linear pin, an ordered pin, a small auto map and a large auto map
- Verify the physical algorithm each ends with
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: small_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: big_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: denied.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Change the profile of a linear pin, an ordered pin, a small auto map and a large auto map")
var linear = filled(AdaptiveSetAttribute.Linear, 3)
var ordered = filled(AdaptiveSetAttribute.Ordered, 3)
var small_auto = fresh()
small_auto.put(1, 1)
var big_auto = fresh()
for i in 0..4:
    big_auto.put(i, i)
linear.set_profile(small())
ordered.set_profile(small())
small_auto.set_profile(small())
big_auto.set_profile(small())
var denied = fresh()
denied.put(1, 1)
denied.set_profile(no_hash())
step("Verify the physical algorithm each ends with")
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(small_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(big_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(denied.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### moves to each attribute and keeps the contents

- Set each attribute on a three-entry map
- Verify the algorithm after each and that no entry was lost
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: hash equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear equals `AdaptiveSetAlgorithm.Linear`
   - Expected: map.len() equals `3)  # oracle: switching never drops an entry`
   - Expected: map.get(2) equals `Some(20)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Set each attribute on a three-entry map")
var map = filled(AdaptiveSetAttribute.Linear, 3)
map.set_attribute(AdaptiveSetAttribute.Hash)
val hash = map.selected_algorithm()
map.set_attribute(AdaptiveSetAttribute.Ordered)
val ordered = map.selected_algorithm()
map.set_attribute(AdaptiveSetAttribute.Linear)
val linear = map.selected_algorithm()
map.set_attribute(AdaptiveSetAttribute.Auto)
step("Verify the algorithm after each and that no entry was lost")
expect(hash).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear).to_equal(AdaptiveSetAlgorithm.Linear)
expect(map.len()).to_equal(3)  # oracle: switching never drops an entry
expect(map.get(2)).to_equal(Some(20))
```

</details>

#### applies a prior only to an auto map for the same site and target

- Apply priors that prefer hash, ordered, linear and a mismatched one
- Verify acceptance and the resulting algorithm
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: denied.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered)  # oracle: no hash allowed, heavy load goes ord... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply priors that prefer hash, ordered, linear and a mismatched one")
var hash = sited()
var ordered = sited()
var linear = sited()
var wrong_site = fresh()
var pin = sited()
pin.set_attribute(AdaptiveSetAttribute.Linear)
var denied = AdaptiveMap.with_site_and_target(no_hash(), "ast://am#1", "t")
step("Verify acceptance and the resulting algorithm")
expect(hash.apply_workload_profile(prior(40, 1, -1, -1))).to_be(true)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.apply_workload_profile(prior(40, 1, 40, 40))).to_be(true)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.apply_workload_profile(prior(1, 1, -1, -1))).to_be(true)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(wrong_site.apply_workload_profile(prior(40, 1, -1, -1))).to_be(false)
expect(pin.apply_workload_profile(prior(40, 1, -1, -1))).to_be(false)
expect(denied.apply_workload_profile(prior(40, 1, -1, -1))).to_be(true)
expect(denied.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)  # oracle: no hash allowed, heavy load goes ordered
```

</details>

#### promotes to ordered after sustained high-collision hash lookups

- Feed four high-collision lookups to a hash-selected auto map
- Verify the fourth lookup closed the window and chose ordered
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: before equals `AdaptiveSetAlgorithm.Hash)  # oracle: window needs 4 lookups`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Feed four high-collision lookups to a hash-selected auto map")
var map = sited()
map.apply_workload_profile(prior(40, 1, -1, -1))
map.observe_live_hash_lookup(10, 10)
map.observe_live_hash_lookup(10, 10)
map.observe_live_hash_lookup(10, 10)
val before = map.selected_algorithm()
map.observe_live_hash_lookup(10, 10)
step("Verify the fourth lookup closed the window and chose ordered")
expect(before).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: window needs 4 lookups
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### ignores live collision feedback unless it is an auto hash map

- Feed high-collision lookups to a linear map, a hash pin and a rejected-ordered map
- Verify none changed algorithm
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: pin.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Feed high-collision lookups to a linear map, a hash pin and a rejected-ordered map")
var linear = fresh()
var pin = pinned(AdaptiveSetAttribute.Hash)
var rejected = fresh()
rejected.apply_workload_profile(prior(40, 1, -1, -1))
rejected.ordered_key_rejected = true
for i in 0..8:
    linear.observe_live_hash_lookup(10, 10)
    pin.observe_live_hash_lookup(10, 10)
    rejected.observe_live_hash_lookup(10, 10)
step("Verify none changed algorithm")
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(pin.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

### Adaptive map keys without a native order

#### keeps insertion order for NaN keys and refuses to order them

- Insert an ordered key, then two NaN keys, then another ordered key
- Verify the snapshot keeps the arrival order, not a sorted one
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: keys.len() equals `4)  # oracle: NaN != NaN so each NaN insert is a new key`
   - Expected: keys[0] equals `1.0`
   - Expected: keys[3] equals `0.5`
   - Expected: map.entries().len() equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert an ordered key, then two NaN keys, then another ordered key")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.with_profile(small())
map.put(1.0, 1)
map.put(nan(), 2)
map.put(nan(), 3)
map.put(0.5, 4)
step("Verify the snapshot keeps the arrival order, not a sorted one")
val keys = map.keys()
expect(keys.len()).to_equal(4)  # oracle: NaN != NaN so each NaN insert is a new key
expect(keys[0]).to_equal(1.0)
expect(keys[3]).to_equal(0.5)
expect(map.entries().len()).to_equal(4)
```

</details>

#### rebuilds a sorted snapshot once the last unorderable key is removed

- Insert 2.0, NaN, 1.0 then replace and remove entries
- Verify arrival order while the NaN lives and a plain map after nothing unorderable remains
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: fallback[0] equals `2.0)  # oracle: 2.0 arrived first`
   - Expected: fallback.len() equals `3`
   - Expected: map.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 2.0, NaN, 1.0 then replace and remove entries")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.with_profile(small())
map.put(2.0, 1)
map.put(nan(), 2)
map.put(1.0, 3)
map.put(2.0, 9)
val fallback = map.keys()
map.remove(1.0)
map.remove(2.0)
step("Verify arrival order while the NaN lives and a plain map after nothing unorderable remains")
expect(fallback[0]).to_equal(2.0)  # oracle: 2.0 arrived first
expect(fallback.len()).to_equal(3)
expect(map.len()).to_equal(1)
```

</details>

#### demotes an auto ordered map when an unorderable key arrives

- Start ordered through a prior, then put a NaN key
- Verify the auto map left ordered storage
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: before equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Start ordered through a prior, then put a NaN key")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.with_site_and_target(small(), "ast://am#1", "t")
map.apply_workload_profile(prior(40, 1, 40, 40))
val before = map.selected_algorithm()
map.put(1.0, 1)
map.put(nan(), 2)
step("Verify the auto map left ordered storage")
expect(before).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.selected_algorithm()).to_not_equal(AdaptiveSetAlgorithm.Ordered)  # oracle: ordered storage cannot hold NaN
expect(map.len()).to_equal(2)
```

</details>

### Adaptive map frozen lookup

#### answers reads from a snapshot and never mutates

- Freeze a linear, a hash and an ordered map and read present and absent keys
- Verify values, sizes and algorithms
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: linear.get(1) equals `Some(10)`
   - Expected: linear.len() equals `2`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Freeze a linear, a hash and an ordered map and read present and absent keys")
val linear = filled(AdaptiveSetAttribute.Linear, 2).frozen_lookup()
val hash = filled(AdaptiveSetAttribute.Hash, 2).frozen_lookup()
val ordered = filled(AdaptiveSetAttribute.Ordered, 2).frozen_lookup()
step("Verify values, sizes and algorithms")
expect(linear.get(1)).to_equal(Some(10))
expect(hash.contains_key(1)).to_be(true)
expect(ordered.get(9).is_none()).to_be(true)
expect(ordered.contains_key(0)).to_be(true)
expect(linear.len()).to_equal(2)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### reports a key without native order as absent from ordered storage

- Freeze an ordered float map and probe with NaN
- Verify NaN is absent and 1.0 is present
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Freeze an ordered float map and probe with NaN")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.with_profile(small())
map.set_attribute(AdaptiveSetAttribute.Ordered)
map.put(1.0, 1)
val frozen = map.frozen_lookup()
step("Verify NaN is absent and 1.0 is present")
expect(frozen.get(nan()).is_none()).to_be(true)
expect(frozen.contains_key(nan())).to_be(false)
expect(frozen.contains_key(1.0)).to_be(true)
```

</details>

### Adaptive map snapshots

#### returns entries and keys sorted for every representation

- Insert 3, 1, 2 into linear, hash and ordered maps
- Verify keys and entries are sorted in each
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.keys() equals `[1, 2, 3])  # oracle: sorted snapshot under every representation`
   - Expected: map.entries()[0].value equals `10`
- Verify the sample capture helper observes the workload
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: maps[0].workload_profile_sample().size_p95 equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 3, 1, 2 into linear, hash and ordered maps")
var maps: [AdaptiveMap<i64, i64>] = []
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    var map = pinned(attribute)
    map.put(3, 30)
    map.put(1, 10)
    map.put(2, 20)
    maps.push(map)
step("Verify keys and entries are sorted in each")
for map in maps:
    expect(map.keys()).to_equal([1, 2, 3])  # oracle: sorted snapshot under every representation
    expect(map.entries()[0].value).to_equal(10)
step("Verify the sample capture helper observes the workload")
expect(maps[0].workload_profile_sample().size_p95).to_equal(3)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 24 |
| Active scenarios | 24 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-004`
- `REQ-PSC-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `eab2e218bd8e3f7911b1cc63fe9b8bc47b0be24a41dc63461f862875b6019c84`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `eab2e218bd8e3f7911b1cc63fe9b8bc47b0be24a41dc63461f862875b6019c84`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `eab2e218bd8e3f7911b1cc63fe9b8bc47b0be24a41dc63461f862875b6019c84`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_map_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_map_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_map_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_map_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 17 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
