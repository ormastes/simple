# adaptive_text_map_mcdc_spec

> AdaptiveTextMap is the text-keyed map with one active physical representation per

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_text_map_mcdc_spec

AdaptiveTextMap is the text-keyed map with one active physical representation per

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_map_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
AdaptiveTextMap is the text-keyed map with one active physical representation per
instance (linear, hash or ordered), chosen from its attribute, a prior workload
and live lookup counts. Readers are collection authors who need the same visible
map behaviour across every transition.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_map_mcdc_spec.spl
## Compatibility and limitations
Panic branches (unknown algorithm name, hash attribute on a no-hash profile,
mismatched embedded workload) end the process and cannot be asserted by a spec.
Stored values are never the empty text here; an empty stored value is tracked
separately as a product defect in the lane report.
## Verification guidance and troubleshooting
A RED scenario names the transition it exercises; compare selected_algorithm
before and after against the thresholds used (limit 2, promotion count 4).

## Scenarios

### Text map lookups

#### answers get from every representation

- Fill linear, hash and ordered pins with three keys and look up a present and an absent key
- Verify values, membership and the linear comparison count
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: map.get("k1") equals `Some("v1")`
   - Expected: linear.observation().lookups equals `2)  # oracle: two gets on every representation, one per key`
   - Expected: linear.observation().misses equals `1`
   - Expected: linear.linear_lookup_comparisons() equals `3)  # oracle: the absent key zz scans all three entries`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Fill linear, hash and ordered pins with three keys and look up a present and an absent key")
var linear = pinned(AdaptiveSetAttribute.Linear, 3)
var hash = pinned(AdaptiveSetAttribute.Hash, 3)
var ordered = pinned(AdaptiveSetAttribute.Ordered, 3)
step("Verify values, membership and the linear comparison count")
for map in [linear, hash, ordered]:
    expect(map.get("k1")).to_equal(Some("v1"))
    expect(map.get("zz").is_none()).to_be(true)
expect(linear.observation().lookups).to_equal(2)  # oracle: two gets on every representation, one per key
expect(linear.observation().misses).to_equal(1)
expect(linear.linear_lookup_comparisons()).to_equal(3)  # oracle: the absent key zz scans all three entries
```

</details>

#### observes hash probes for a sited hash pin

- Look up in a sited hash pin and an auto map moved to hash by a prior
- Verify answers
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: bound.get("a") equals `Some("1")`
   - Expected: auto.get("a") equals `Some("1")`
   - Expected: auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Look up in a sited hash pin and an auto map moved to hash by a prior")
var bound = sited(small())
bound.set_attribute(AdaptiveSetAttribute.Hash)
bound.put("a", "1")
var auto = sited(small())
auto.apply_workload_profile(prior(40, 1, -1, -1))
auto.put("a", "1")
step("Verify answers")
expect(bound.get("a")).to_equal(Some("1"))
expect(bound.get("b").is_none()).to_be(true)
expect(auto.get("a")).to_equal(Some("1"))
expect(auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### promotes by lookup count and demotes when small

- Grow an auto map past the limit and shrink it; separately look up four times
- Verify the transitions
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: grown equals `AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: busy.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: 4 lookups reach the promotion count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Grow an auto map past the limit and shrink it; separately look up four times")
var map = AdaptiveTextMap.with_profile(small())
for i in 0..4:
    map.put("k{i}", "v")
val grown = map.selected_algorithm()
for i in 0..4:
    map.remove("k{i}")
var busy = AdaptiveTextMap.with_profile(small())
busy.put("a", "1")
for i in 0..4:
    busy.get("a")
step("Verify the transitions")
expect(grown).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(busy.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 4 lookups reach the promotion count
```

</details>

### Text map mutation

#### inserts, replaces and removes in every representation

- Put a key twice and remove a present and an absent key in each representation
   - Expected: map.get("a") equals `Some("2")`
   - Expected: map.remove("a") equals `Some("2")`
   - Expected: map.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Put a key twice and remove a present and an absent key in each representation")
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    var map = pinned(attribute, 0)
    expect(map.put("a", "1")).to_be(true)
    expect(map.put("a", "2")).to_be(false)  # oracle: replacement is not a new key
    expect(map.get("a")).to_equal(Some("2"))
    expect(map.remove("zz").is_none()).to_be(true)
    expect(map.remove("a")).to_equal(Some("2"))
    expect(map.len()).to_equal(0)
```

</details>

#### clears back to the pinned or preferred algorithm

- Clear ordered and hash pins, hash- and ordered-preferring auto maps and a plain auto map
- Verify each algorithm after the clear
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: prefer_hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: prefer_ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: plain.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Clear ordered and hash pins, hash- and ordered-preferring auto maps and a plain auto map")
var ordered = pinned(AdaptiveSetAttribute.Ordered, 2)
var hash = pinned(AdaptiveSetAttribute.Hash, 2)
var prefer_hash = sited(small())
prefer_hash.apply_workload_profile(prior(40, 1, -1, -1))
var prefer_ordered = sited(small())
prefer_ordered.apply_workload_profile(prior(40, 1, 40, 40))
var plain = AdaptiveTextMap.with_profile(small())
for i in 0..4:
    plain.put("k{i}", "v")
ordered.clear()
hash.clear()
prefer_hash.clear()
prefer_ordered.clear()
plain.clear()
step("Verify each algorithm after the clear")
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(prefer_hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(prefer_ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(plain.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### reconciles storage when the profile or attribute changes

- Change the profile of an ordered pin, a linear pin, a small auto map, a large auto map and a map denied hash
- Verify the algorithm each ends in, then walk attributes
   - Exec capture: after_step
   - Evidence: execution result verified by 8 expected checks
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: small_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: big_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: denied.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: hashed equals `AdaptiveSetAlgorithm.Hash`
   - Expected: walk.len() equals `3)  # oracle: attribute changes keep the entries`
   - Expected: denied_attr.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Change the profile of an ordered pin, a linear pin, a small auto map, a large auto map and a map denied hash")
var ordered = pinned(AdaptiveSetAttribute.Ordered, 3)
var linear = pinned(AdaptiveSetAttribute.Linear, 3)
var small_auto = AdaptiveTextMap.with_profile(small())
small_auto.put("a", "1")
var big_auto = AdaptiveTextMap.with_profile(small())
for i in 0..4:
    big_auto.put("k{i}", "v")
var denied = AdaptiveTextMap.with_profile(small())
denied.put("a", "1")
ordered.set_profile(small())
linear.set_profile(small())
small_auto.set_profile(small())
big_auto.set_profile(small())
denied.set_profile(no_hash())
step("Verify the algorithm each ends in, then walk attributes")
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(small_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(big_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(denied.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
var walk = pinned(AdaptiveSetAttribute.Linear, 3)
walk.set_attribute(AdaptiveSetAttribute.Hash)
val hashed = walk.selected_algorithm()
walk.set_attribute(AdaptiveSetAttribute.Ordered)
walk.set_attribute(AdaptiveSetAttribute.Auto)
expect(hashed).to_equal(AdaptiveSetAlgorithm.Hash)
expect(walk.len()).to_equal(3)  # oracle: attribute changes keep the entries
var denied_attr = AdaptiveTextMap.with_profile(no_hash())
denied_attr.put("a", "1")
denied_attr.set_attribute(AdaptiveSetAttribute.Auto)
expect(denied_attr.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### applies a prior only to an auto map at the exact site

- Apply hash-heavy, ordered-heavy, light, mismatched and pinned cases and no-hash cases
- Verify acceptance and algorithm
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: light.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: denied_size.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: denied_lookups.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: denied_light.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply hash-heavy, ordered-heavy, light, mismatched and pinned cases and no-hash cases")
var hash = sited(small())
var ordered = sited(small())
var light = sited(small())
var other = AdaptiveTextMap.with_profile(small())
var pin = sited(small())
pin.set_attribute(AdaptiveSetAttribute.Linear)
var denied_size = sited(no_hash())
var denied_lookups = sited(no_hash())
var denied_light = sited(no_hash())
step("Verify acceptance and algorithm")
expect(hash.apply_workload_profile(prior(40, 1, -1, -1))).to_be(true)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.apply_workload_profile(prior(40, 1, 40, 40))).to_be(true)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(light.apply_workload_profile(prior(1, 1, -1, -1))).to_be(true)
expect(light.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(other.apply_workload_profile(prior(40, 1, -1, -1))).to_be(false)
expect(pin.apply_workload_profile(prior(40, 1, -1, -1))).to_be(false)
expect(denied_size.apply_workload_profile(prior(1, 9, -1, -1))).to_be(true)
expect(denied_size.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(denied_lookups.apply_workload_profile(prior(40, 1, -1, -1))).to_be(true)
expect(denied_lookups.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(denied_light.apply_workload_profile(prior(1, 1, -1, -1))).to_be(true)
expect(denied_light.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### moves to ordered after sustained high-collision hash lookups and ignores them otherwise

- Feed four high-collision lookups to an auto hash map, a linear map and a hash pin
- Verify only the auto hash map changed
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: hot.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: pin.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Feed four high-collision lookups to an auto hash map, a linear map and a hash pin")
var hot = sited(small())
hot.apply_workload_profile(prior(40, 1, -1, -1))
var linear = AdaptiveTextMap.with_profile(small())
var pin = pinned(AdaptiveSetAttribute.Hash, 1)
for i in 0..4:
    hot.observe_live_hash_lookup(10, 10)
    linear.observe_live_hash_lookup(10, 10)
    pin.observe_live_hash_lookup(10, 10)
step("Verify only the auto hash map changed")
expect(hot.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(pin.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### applies attribute names and prior feedback at construction

- Attribute with every name, at a site with and without an installed prior, and with an embedded prior
- Verify attribute, algorithm and site binding
   - Exec capture: after_step
   - Evidence: execution result verified by 11 expected checks
   - Expected: auto.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: linear.algorithm_attribute() equals `AdaptiveSetAttribute.Linear`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: at_site.observation().site_id equals `ast://tm#1`
   - Expected: unknown.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: keeps.observation().site_id equals `"ast://tm#5")  # oracle: an existing site is kept`
   - Expected: embedded.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: pinned_embedded.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: unbound.observation().target_profile_id equals `t`
   - Expected: with_attr.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Attribute with every name, at a site with and without an installed prior, and with an embedded prior")
val auto = AdaptiveTextMap.attributed(AdaptiveTextMap.with_profile(small()), "auto")
val linear = AdaptiveTextMap.attributed(AdaptiveTextMap.with_profile(small()), "linear")
val hash = AdaptiveTextMap.attributed(AdaptiveTextMap.with_profile(small()), "hash")
val ordered = AdaptiveTextMap.attributed(AdaptiveTextMap.with_profile(small()), "ordered")
val installed = adaptive_set_install_feedback("t", [prior(10, 1, -1, -1)])
val at_site = AdaptiveTextMap.attributed_at_site(AdaptiveTextMap.with_profile(small()), "auto", "ast://tm#1")
val unknown = AdaptiveTextMap.attributed_at_site(AdaptiveTextMap.with_profile(small()), "auto", "ast://tm#9")
val keeps = AdaptiveTextMap.attributed_at_site(AdaptiveTextMap.with_site_and_target(small(), "ast://tm#5", "t"), "linear", "ast://tm#1")
adaptive_set_clear_feedback()
val embedded = AdaptiveTextMap.attributed_with_prior_at_site(sited(small()), "auto", "ast://tm#1", "t", 1, 1, 40, 40, 0, -1, -1)
val pinned_embedded = AdaptiveTextMap.attributed_with_prior_at_site(sited(small()), "linear", "ast://tm#1", "t", 1, 1, 40, 40, 0, -1, -1)
val unbound = AdaptiveTextMap.attributed_with_prior_at_site(AdaptiveTextMap.with_profile(small()), "linear", "ast://tm#1", "t", 1, 1, 40, 40, 0, -1, -1)
val with_attr = AdaptiveTextMap.with_attribute(small(), "", "", AdaptiveSetAttribute.Hash)
step("Verify attribute, algorithm and site binding")
expect(auto.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(linear.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Linear)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(installed).to_be(true)
expect(at_site.observation().site_id).to_equal("ast://tm#1")
expect(unknown.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(keeps.observation().site_id).to_equal("ast://tm#5")  # oracle: an existing site is kept
expect(embedded.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(pinned_embedded.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(unbound.observation().target_profile_id).to_equal("t")
expect(with_attr.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### returns sorted keys and entries and a workload sample for every representation

- Insert c, a, b into each representation and snapshot
   - Expected: map.keys() equals `["a", "b", "c"])  # oracle: sorted snapshot under every representation`
   - Expected: map.entries()[1].value equals `2`
   - Expected: map.workload_profile_sample().size_p95 equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Insert c, a, b into each representation and snapshot")
for attribute in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    var map = sited(small())
    map.set_attribute(attribute)
    map.put("c", "3")
    map.put("a", "1")
    map.put("b", "2")
    expect(map.keys()).to_equal(["a", "b", "c"])  # oracle: sorted snapshot under every representation
    expect(map.entries()[1].value).to_equal("2")
    expect(map.workload_profile_sample().size_p95).to_equal(3)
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

- `REQ-PSC-002`
- `REQ-PSC-003`
- `REQ-PSC-001`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e706561d74eca4aef2f2543327ce7219936db7372c42b00d483f97767ee9a8b7`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e706561d74eca4aef2f2543327ce7219936db7372c42b00d483f97767ee9a8b7`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e706561d74eca4aef2f2543327ce7219936db7372c42b00d483f97767ee9a8b7`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_map_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_text_map_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=80 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_text_map_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_text_map_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_text_map_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
src/collections/coverage/adaptive_text_map_mcdc_spec.spl:104:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'inserts, replaces and removes in every representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/coverage/adaptive_text_map_mcdc_spec.spl:254:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns sorted keys and entries and a workload sample for every representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
