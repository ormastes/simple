# adaptive_text_set_mcdc_spec

> AdaptiveTextSet and the helpers around it (profile normalisation, workload-prior

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 18 | 18 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_text_set_mcdc_spec

AdaptiveTextSet and the helpers around it (profile normalisation, workload-prior

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_set_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
AdaptiveTextSet and the helpers around it (profile normalisation, workload-prior
validation, the run-scoped feedback catalogue, the live collision window) choose
linear, hash or ordered storage per instance. Readers are collection and profile
authors who need each admission rule and transition pinned.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_set_mcdc_spec.spl
## Compatibility and limitations
Panic branches (unknown algorithm name, hash attribute on a no-hash profile,
mismatched embedded workload) end the process and cannot be asserted by a spec.
## Verification guidance and troubleshooting
A RED admission scenario names the rejected field of the prior; a RED transition
scenario names the profile thresholds it used (limit 2, promotion count 4).

## Scenarios

### Workload prior admission

#### accepts a consistent prior for the exact site and target

- Validate a consistent single-sample prior
- Verify it is admitted
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Validate a consistent single-sample prior")
val ok = adaptive_set_workload_profile_matches(good(), "ast://ts#1", "t")
step("Verify it is admitted")
expect(ok).to_be(true)  # oracle: hits plus misses equal lookups
```

</details>

#### rejects each identity and range violation

- Break one field at a time
- Verify every one is rejected
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Break one field at a time")
val empty_site = adaptive_set_workload_profile_matches(good(), "", "t")
val empty_target = adaptive_set_workload_profile_matches(good(), "ast://ts#1", "")
val other_site = adaptive_set_workload_profile_matches(good(), "ast://other", "t")
val other_target = adaptive_set_workload_profile_matches(good(), "ast://ts#1", "x")
val zero_samples = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 0, 1, 10, 10, 0), "ast://ts#1", "t")
val negative_size = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 1, -1, 10, 10, 0), "ast://ts#1", "t")
val negative_lookups = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 1, 1, -1, 10, 0), "ast://ts#1", "t")
val negative_hits = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 1, 1, 10, -1, 0), "ast://ts#1", "t")
val negative_misses = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 1, 1, 10, 10, -1), "ast://ts#1", "t")
step("Verify every one is rejected")
expect(empty_site).to_be(false)
expect(empty_target).to_be(false)
expect(other_site).to_be(false)
expect(other_target).to_be(false)
expect(zero_samples).to_be(false)
expect(negative_size).to_be(false)
expect(negative_lookups).to_be(false)
expect(negative_hits).to_be(false)
expect(negative_misses).to_be(false)
```

</details>

#### rejects counts that disagree with each other

- Offer hits above lookups, misses above lookups, and a single sample that does not add up
- Verify only the multi-sample aggregate is tolerated
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Offer hits above lookups, misses above lookups, and a single sample that does not add up")
val hits_high = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 2, 1, 5, 6, 0), "ast://ts#1", "t")
val misses_high = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 2, 1, 5, 0, 6), "ast://ts#1", "t")
val mismatch = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 1, 1, 10, 8, 1), "ast://ts#1", "t")
val aggregate = adaptive_set_workload_profile_matches(sample("ast://ts#1", "t", 2, 1, 10, 8, 1), "ast://ts#1", "t")
step("Verify only the multi-sample aggregate is tolerated")
expect(hits_high).to_be(false)
expect(misses_high).to_be(false)
expect(mismatch).to_be(false)  # oracle: one sample needs hits = lookups - misses
expect(aggregate).to_be(true)  # oracle: aggregates are not forced to add up
```

</details>

#### checks the probe and collision pair

- Offer probes below the sentinel, collisions below the sentinel, a half-measured pair and collisions above probes
- Verify only the consistent measured pair is accepted
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Offer probes below the sentinel, collisions below the sentinel, a half-measured pair and collisions above probes")
val low_probe = adaptive_set_workload_profile_matches(prior_with(10, 1, -2, -1), "ast://ts#1", "t")
val low_collision = adaptive_set_workload_profile_matches(prior_with(10, 1, -1, -2), "ast://ts#1", "t")
val half = adaptive_set_workload_profile_matches(prior_with(10, 1, 5, -1), "ast://ts#1", "t")
val inverted = adaptive_set_workload_profile_matches(prior_with(10, 1, 3, 5), "ast://ts#1", "t")
val measured = adaptive_set_workload_profile_matches(prior_with(10, 1, 5, 3), "ast://ts#1", "t")
step("Verify only the consistent measured pair is accepted")
expect(low_probe).to_be(false)
expect(low_collision).to_be(false)
expect(half).to_be(false)
expect(inverted).to_be(false)
expect(measured).to_be(true)
```

</details>

### Run-scoped feedback catalogue

#### installs a valid catalogue and answers by site and target

- Install one prior and ask for it and for another target and for an unknown site
- Verify the lookups and the cleared state
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: hit.unwrap().lookup_count_p95 equals `10`
   - Expected: target equals `t`
   - Expected: adaptive_set_feedback_target() equals `"")  # oracle: no catalogue means no target`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install one prior and ask for it and for another target and for an unknown site")
val installed = adaptive_set_install_feedback("t", [good()])
val hit = adaptive_set_feedback_for_site("ast://ts#1", "t")
val miss_site = adaptive_set_feedback_for_site("ast://ts#2", "t")
val miss_target = adaptive_set_feedback_for_site("ast://ts#1", "x")
val target = adaptive_set_feedback_target()
adaptive_set_clear_feedback()
val cleared = adaptive_set_feedback_for_site("ast://ts#1", "t")
step("Verify the lookups and the cleared state")
expect(installed).to_be(true)
expect(hit.unwrap().lookup_count_p95).to_equal(10)
expect(miss_site.is_none()).to_be(true)  # oracle: an unknown site has no profile, not the first one
expect(miss_target.is_none()).to_be(true)
expect(target).to_equal("t")
expect(cleared.is_none()).to_be(true)
expect(adaptive_set_feedback_target()).to_equal("")  # oracle: no catalogue means no target
```

</details>

#### refuses malformed catalogues

- Install with a bad target, a non-AST site, a separator in the site, a duplicate site and a mismatched target
- Verify every one is refused and nothing was installed
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: adaptive_set_feedback_target() equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install with a bad target, a non-AST site, a separator in the site, a duplicate site and a mismatched target")
val empty_target = adaptive_set_install_feedback("", [good()])
val semicolon_target = adaptive_set_install_feedback("a;b", [good()])
val newline_target = adaptive_set_install_feedback("a\nb", [good()])
val cr_target = adaptive_set_install_feedback("a\rb", [good()])
val not_ast = adaptive_set_install_feedback("t", [sample("file://x", "t", 1, 1, 10, 10, 0)])
val semicolon_site = adaptive_set_install_feedback("t", [sample("ast://a;b", "t", 1, 1, 10, 10, 0)])
val newline_site = adaptive_set_install_feedback("t", [sample("ast://a\nb", "t", 1, 1, 10, 10, 0)])
val cr_site = adaptive_set_install_feedback("t", [sample("ast://a\rb", "t", 1, 1, 10, 10, 0)])
val other_target = adaptive_set_install_feedback("t", [sample("ast://ts#1", "x", 1, 1, 10, 10, 0)])
val duplicate = adaptive_set_install_feedback("t", [good(), good()])
step("Verify every one is refused and nothing was installed")
expect(empty_target).to_be(false)
expect(semicolon_target).to_be(false)
expect(newline_target).to_be(false)
expect(cr_target).to_be(false)
expect(not_ast).to_be(false)
expect(semicolon_site).to_be(false)
expect(newline_site).to_be(false)
expect(cr_site).to_be(false)
expect(other_target).to_be(false)
expect(duplicate).to_be(false)
expect(adaptive_set_feedback_target()).to_equal("")
```

</details>

### Profile helpers

#### normalises thresholds and reports hash support

- Normalise negative and zero thresholds and check hash support per attribute
- Verify the clamps and the support rule
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: clamped.linear_size_limit equals `0)  # oracle: a negative limit becomes zero`
   - Expected: clamped.lookup_promotion_count equals `1)  # oracle: the promotion count is at least one`
   - Expected: kept.linear_size_limit equals `2`
   - Expected: adaptive_set_default_profile().linear_size_limit equals `8)  # oracle: default limit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Normalise negative and zero thresholds and check hash support per attribute")
val clamped = adaptive_set_normalize_profile(AdaptiveSetProfile(linear_size_limit: -5, lookup_promotion_count: 0, allow_hash: true))
val kept = adaptive_set_normalize_profile(small())
step("Verify the clamps and the support rule")
expect(clamped.linear_size_limit).to_equal(0)  # oracle: a negative limit becomes zero
expect(clamped.lookup_promotion_count).to_equal(1)  # oracle: the promotion count is at least one
expect(kept.linear_size_limit).to_equal(2)
expect(adaptive_set_default_profile().linear_size_limit).to_equal(8)  # oracle: default limit
expect(adaptive_set_attribute_supported(no_hash(), AdaptiveSetAttribute.Hash)).to_be(false)
expect(adaptive_set_attribute_supported(no_hash(), AdaptiveSetAttribute.Ordered)).to_be(true)
expect(adaptive_set_attribute_supported(small(), AdaptiveSetAttribute.Hash)).to_be(true)
```

</details>

#### closes the live collision window at the threshold

- Step a window of threshold 4 with high-collision and low-collision lookups
- Verify the carried counters and the closing verdict
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: open.0 equals `1)  # oracle: one lookup so far`
   - Expected: open.1 equals `1)  # oracle: it collided heavily`
   - Expected: clean.1 equals `0)  # oracle: no probes means no high-collision lookup`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Step a window of threshold 4 with high-collision and low-collision lookups")
val open = adaptive_set_live_collision_step(0, 0, 4, 10, 10)
val clean = adaptive_set_live_collision_step(0, 0, 4, 0, 0)
val closes_hot = adaptive_set_live_collision_step(3, 3, 4, 10, 10)
val closes_cold = adaptive_set_live_collision_step(3, 0, 4, 10, 0)
step("Verify the carried counters and the closing verdict")
expect(open.0).to_equal(1)  # oracle: one lookup so far
expect(open.1).to_equal(1)  # oracle: it collided heavily
expect(open.2).to_be(false)
expect(clean.1).to_equal(0)  # oracle: no probes means no high-collision lookup
expect(closes_hot.2).to_be(true)  # oracle: 4 of 4 lookups collided, above a quarter
expect(closes_cold.2).to_be(false)
```

</details>

### Text set storage selection

#### inserts, tests and removes in every representation

- Insert a key twice into linear, hash and ordered pins and remove a present and an absent key
- Verify novelty, membership and removal
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: set.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert a key twice into linear, hash and ordered pins and remove a present and an absent key")
var linear = pinned(AdaptiveSetAttribute.Linear, 0)
var hash = pinned(AdaptiveSetAttribute.Hash, 0)
var ordered = pinned(AdaptiveSetAttribute.Ordered, 0)
step("Verify novelty, membership and removal")
for set in [linear, hash, ordered]:
    expect(set.insert("a")).to_be(true)
    expect(set.insert("a")).to_be(false)  # oracle: duplicate
    expect(set.contains("a")).to_be(true)
    expect(set.contains("z")).to_be(false)
    expect(set.remove("z")).to_be(false)
    expect(set.remove("a")).to_be(true)
    expect(set.len()).to_equal(0)
```

</details>

#### observes hash lookups when a site exists or the attribute is auto

- Look up in a sited hash pin and in an unsited hash pin
- Verify answers and counters
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: bound.observation().lookups equals `2)  # oracle: two contains calls`
   - Expected: bound.observation().hits equals `1`
   - Expected: bound.observation().misses equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Look up in a sited hash pin and in an unsited hash pin")
var bound = sited(small())
bound.set_attribute(AdaptiveSetAttribute.Hash)
bound.insert("a")
var plain = pinned(AdaptiveSetAttribute.Hash, 1)
step("Verify answers and counters")
expect(bound.contains("k0")).to_be(false)
expect(bound.contains("a")).to_be(true)
expect(plain.contains("k0")).to_be(true)
expect(bound.observation().lookups).to_equal(2)  # oracle: two contains calls
expect(bound.observation().hits).to_equal(1)
expect(bound.observation().misses).to_equal(1)
```

</details>

#### promotes an auto set by size and by lookups, and demotes it when small

- Grow an auto set past the limit, then shrink it
- Verify growth promoted, shrink demoted, and lookups promoted
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: grown equals `AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: busy.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: 4 lookups reach the promotion count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Grow an auto set past the limit, then shrink it")
var set = AdaptiveTextSet.with_profile(small())
for i in 0..4:
    set.insert("k{i}")
val grown = set.selected_algorithm()
for i in 0..4:
    set.remove("k{i}")
var busy = AdaptiveTextSet.with_profile(small())
busy.insert("a")
for i in 0..4:
    busy.contains("a")
step("Verify growth promoted, shrink demoted, and lookups promoted")
expect(grown).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 3 entries exceed the limit of 2
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(busy.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 4 lookups reach the promotion count
```

</details>

#### keeps an ordered pin ordered after removals

- Pin ordered, insert and remove
- Verify ordered storage and the surviving sorted values
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.snapshot_values() equals `["k0", "k2"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Pin ordered, insert and remove")
var set = pinned(AdaptiveSetAttribute.Ordered, 3)
set.remove("k1")
step("Verify ordered storage and the surviving sorted values")
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.snapshot_values()).to_equal(["k0", "k2"])
```

</details>

#### clears back to the pinned or preferred algorithm

- Clear an ordered pin, a hash pin, a hash-preferring auto set, an ordered-preferring auto set and a plain auto set
- Verify each algorithm after the clear
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: prefer_hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: prefer_ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: plain.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: no_hash_set.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Clear an ordered pin, a hash pin, a hash-preferring auto set, an ordered-preferring auto set and a plain auto set")
var ordered = pinned(AdaptiveSetAttribute.Ordered, 2)
var hash = pinned(AdaptiveSetAttribute.Hash, 2)
var prefer_hash = sited(small())
prefer_hash.apply_workload_profile(prior_with(40, 1, -1, -1))
var prefer_ordered = sited(small())
prefer_ordered.apply_workload_profile(prior_with(40, 1, 40, 40))
var plain = AdaptiveTextSet.with_profile(small())
for i in 0..4:
    plain.insert("k{i}")
var no_hash_set = pinned(AdaptiveSetAttribute.Linear, 1)
ordered.clear()
hash.clear()
prefer_hash.clear()
prefer_ordered.clear()
plain.clear()
no_hash_set.clear()
step("Verify each algorithm after the clear")
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(prefer_hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(prefer_ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(plain.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(no_hash_set.len()).to_equal(0)
```

</details>

#### reconciles storage when the profile or attribute changes

- Change the profile of ordered, linear, small-auto, large-auto and no-hash sets
- Verify the algorithm each ends in
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: linear.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: small_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: big_auto.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: denied.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
- Verify attribute changes keep the values
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: hashed equals `AdaptiveSetAlgorithm.Hash`
   - Expected: changing.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Change the profile of ordered, linear, small-auto, large-auto and no-hash sets")
var ordered = pinned(AdaptiveSetAttribute.Ordered, 3)
var linear = pinned(AdaptiveSetAttribute.Linear, 3)
var small_auto = AdaptiveTextSet.with_profile(small())
small_auto.insert("a")
var big_auto = AdaptiveTextSet.with_profile(small())
for i in 0..4:
    big_auto.insert("k{i}")
var denied = AdaptiveTextSet.with_profile(small())
denied.insert("a")
ordered.set_profile(small())
linear.set_profile(small())
small_auto.set_profile(small())
big_auto.set_profile(small())
denied.set_profile(no_hash())
step("Verify the algorithm each ends in")
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(small_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(big_auto.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(denied.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
step("Verify attribute changes keep the values")
var changing = pinned(AdaptiveSetAttribute.Linear, 3)
changing.set_attribute(AdaptiveSetAttribute.Hash)
val hashed = changing.selected_algorithm()
changing.set_attribute(AdaptiveSetAttribute.Ordered)
changing.set_attribute(AdaptiveSetAttribute.Auto)
expect(hashed).to_equal(AdaptiveSetAlgorithm.Hash)
expect(changing.len()).to_equal(3)
```

</details>

#### applies a prior only to an auto set at the exact site

- Apply hash-heavy, ordered-heavy, light and mismatched priors, and a prior to a no-hash set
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
step("Apply hash-heavy, ordered-heavy, light and mismatched priors, and a prior to a no-hash set")
var hash = sited(small())
var ordered = sited(small())
var light = sited(small())
var other = AdaptiveTextSet.with_profile(small())
var pin = sited(small())
pin.set_attribute(AdaptiveSetAttribute.Linear)
var denied_size = sited(no_hash())
var denied_lookups = sited(no_hash())
var denied_light = sited(no_hash())
step("Verify acceptance and algorithm")
expect(hash.apply_workload_profile(prior_with(40, 1, -1, -1))).to_be(true)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.apply_workload_profile(prior_with(40, 1, 40, 40))).to_be(true)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(light.apply_workload_profile(prior_with(1, 1, -1, -1))).to_be(true)
expect(light.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(other.apply_workload_profile(prior_with(40, 1, -1, -1))).to_be(false)
expect(pin.apply_workload_profile(prior_with(40, 1, -1, -1))).to_be(false)
expect(denied_size.apply_workload_profile(prior_with(1, 9, -1, -1))).to_be(true)
expect(denied_size.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(denied_lookups.apply_workload_profile(prior_with(40, 1, -1, -1))).to_be(true)
expect(denied_lookups.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(denied_light.apply_workload_profile(prior_with(1, 1, -1, -1))).to_be(true)
expect(denied_light.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### moves to ordered after sustained high-collision hash lookups and ignores them otherwise

- Feed four high-collision lookups to an auto hash set and to a linear and a pinned set
- Verify only the auto hash set changed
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
step("Feed four high-collision lookups to an auto hash set and to a linear and a pinned set")
var hot = sited(small())
hot.apply_workload_profile(prior_with(40, 1, -1, -1))
var linear = AdaptiveTextSet.with_profile(small())
var pin = pinned(AdaptiveSetAttribute.Hash, 1)
for i in 0..4:
    hot.observe_live_hash_lookup(10, 10)
    linear.observe_live_hash_lookup(10, 10)
    pin.observe_live_hash_lookup(10, 10)
step("Verify only the auto hash set changed")
expect(hot.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(linear.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(pin.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### applies attribute names and prior feedback at construction

- Attribute with every name, at a site with and without an installed prior, and with an embedded prior
- Verify attribute, algorithm and site binding
   - Exec capture: after_step
   - Evidence: execution result verified by 10 expected checks
   - Expected: auto.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: linear.algorithm_attribute() equals `AdaptiveSetAttribute.Linear`
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: at_site.observation().site_id equals `ast://ts#1`
   - Expected: unknown.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: keeps.observation().site_id equals `"ast://ts#5")  # oracle: an existing site is kept`
   - Expected: embedded.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: pinned_embedded.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: unbound.observation().target_profile_id equals `t`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Attribute with every name, at a site with and without an installed prior, and with an embedded prior")
val auto = AdaptiveTextSet.attributed(AdaptiveTextSet.with_profile(small()), "auto")
val linear = AdaptiveTextSet.attributed(AdaptiveTextSet.with_profile(small()), "linear")
val hash = AdaptiveTextSet.attributed(AdaptiveTextSet.with_profile(small()), "hash")
val ordered = AdaptiveTextSet.attributed(AdaptiveTextSet.with_profile(small()), "ordered")
val installed = adaptive_set_install_feedback("t", [good()])
val at_site = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.with_profile(small()), "auto", "ast://ts#1")
val unknown = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.with_profile(small()), "auto", "ast://ts#9")
val keeps = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.with_site_and_target(small(), "ast://ts#5", "t"), "linear", "ast://ts#1")
adaptive_set_clear_feedback()
val embedded = AdaptiveTextSet.attributed_with_prior_at_site(sited(small()), "auto", "ast://ts#1", "t", 1, 1, 40, 40, 0, -1, -1)
val pinned_embedded = AdaptiveTextSet.attributed_with_prior_at_site(sited(small()), "linear", "ast://ts#1", "t", 1, 1, 40, 40, 0, -1, -1)
val unbound = AdaptiveTextSet.attributed_with_prior_at_site(AdaptiveTextSet.with_profile(small()), "linear", "ast://ts#1", "t", 1, 1, 40, 40, 0, -1, -1)
step("Verify attribute, algorithm and site binding")
expect(auto.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(linear.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Linear)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(installed).to_be(true)
expect(at_site.observation().site_id).to_equal("ast://ts#1")
expect(unknown.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(keeps.observation().site_id).to_equal("ast://ts#5")  # oracle: an existing site is kept
expect(embedded.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(pinned_embedded.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(unbound.observation().target_profile_id).to_equal("t")
```

</details>

#### reports counters, samples, frozen lookups and the sorted snapshot

- Fill a sited set, look up, freeze and snapshot it
- Verify the counters and the sorted view
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: set.linear_lookup_comparisons() equals `2)  # oracle: a is the second linear entry`
   - Expected: set.workload_profile_sample().lookup_count_p95 equals `1`
   - Expected: set.snapshot_values() equals `["a", "b"]`
   - Expected: frozen.len() equals `2`
   - Expected: hash.snapshot_values() equals `["k0", "k1"]`
   - Expected: ordered.snapshot_values() equals `["k0", "k1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Fill a sited set, look up, freeze and snapshot it")
var set = sited(small())
set.insert("b")
set.insert("a")
set.contains("a")
val frozen = set.frozen_lookup()
step("Verify the counters and the sorted view")
expect(set.linear_lookup_comparisons()).to_equal(2)  # oracle: a is the second linear entry
expect(set.workload_profile_sample().lookup_count_p95).to_equal(1)
expect(set.snapshot_values()).to_equal(["a", "b"])
expect(frozen.contains("b")).to_be(true)
expect(frozen.len()).to_equal(2)
var hash = pinned(AdaptiveSetAttribute.Hash, 2)
var ordered = pinned(AdaptiveSetAttribute.Ordered, 2)
expect(hash.snapshot_values()).to_equal(["k0", "k1"])
expect(ordered.snapshot_values()).to_equal(["k0", "k1"])
expect(hash.frozen_lookup().contains("k0")).to_be(true)
expect(ordered.frozen_lookup().contains("k9")).to_be(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 18 |
| Active scenarios | 18 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-004`
- `REQ-PSC-001`
- `REQ-PSC-002`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `475cb95314356e4d615eb5ae2d82ae243b156cb3d002cb9ba5ca70df197b0e38`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `475cb95314356e4d615eb5ae2d82ae243b156cb3d002cb9ba5ca70df197b0e38`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `475cb95314356e4d615eb5ae2d82ae243b156cb3d002cb9ba5ca70df197b0e38`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_set_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_text_set_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_text_set_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_text_set_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_text_set_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 9 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
