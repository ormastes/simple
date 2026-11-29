# adaptive_text_set_spec

> Executable contract of the per-container algorithm selection of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 20 | 20 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_text_set_spec

Executable contract of the per-container algorithm selection of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_set_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract of the per-container algorithm selection of
`AdaptiveTextSet`, the text-keyed adaptive set: automatic promotion from linear
to hash storage by lookup count or size, demotion after removals, a live
collision window that moves a hash set to ordered storage, normalization of
invalid thresholds, admission of a matching prior workload profile, reuse of a
measured sample only for the same site and target, and source attributes that
pin one container's storage without touching others. It is written for the
adaptive-collection maintainers who own
`src/lib/nogc_sync_mut/src/collections/adaptive_text_set.spl`.
Requirements: REQ-PSC-001, REQ-PSC-002, REQ-PSC-003, REQ-PSC-004, REQ-PSC-005.
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_set_spec.spl
Scenarios build sets from an `AdaptiveSetProfile` with small thresholds, drive
inserts, lookups and removals, optionally apply an `AdaptiveSetWorkloadProfile`
or a source attribute, and read `selected_algorithm()`, `observation()` and the
workload sample back.
## Compatibility and limitations
The spec carries the in-development tag: it tracks the merge fallout recorded in
doc/08_tracking/bug/pr1870_pr1830_unreviewed_merge_fallout_2026-09-28.md and is
skipped in whole-suite runs. The collision scenario relies on FNV-1a hashing
alpha and beta to the same slot of the four-slot table. Text keys only; generic
integer keys are covered by the generic collection specs.
## Verification guidance and troubleshooting
A wrong selected algorithm means a promotion threshold, collision window, prior
profile or attribute override changed behaviour. Inflated live observations after
applying a prior mean sample data leaked into live counters. A prior accepted
for the wrong site or target means admission no longer binds samples to their
declaration.

## Scenarios

### AdaptiveTextSet per-container algorithm selection

#### moves an auto hash set to ordered after a live collision window

- Insert alpha into a set that promotes straight to hash and look it up four times
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Look up beta, which collides with alpha in the four-slot table, until the collision window closes
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
- Pin hash storage on a second set and verify collisions never move it
   - Expected: forced.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Insert alpha into a set that promotes straight to hash and look it up four times")
val policy = AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 4, allow_hash: true)
var set = AdaptiveTextSet.with_profile(policy)
expect(set.insert("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
for _ in 0..4:
    expect(set.contains("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
step("Look up beta, which collides with alpha in the four-slot table, until the collision window closes")
# FNV-1a hashes alpha and beta to the same slot in this four-slot table.
for _ in 0..4:
    expect(set.contains("beta")).to_be(false)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.contains("alpha")).to_be(true)
set.clear()
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
step("Pin hash storage on a second set and verify collisions never move it")
var forced = AdaptiveTextSet.with_attribute(
    policy, "", "", AdaptiveSetAttribute.Hash)
forced.insert("alpha")
for _ in 0..8:
    forced.contains("beta")
expect(forced.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### uses ordered storage for a hot no-hash profile and retains membership

- Insert alpha, apply a hot sample under a no-hash profile and verify ordered storage keeps membership
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Insert alpha, apply a hot sample under a no-hash profile and verify ordered storage keeps membership")
val policy = AdaptiveSetProfile(linear_size_limit: 2, lookup_promotion_count: 32, allow_hash: false)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://set/no-hash#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 3, lookup_count_p95: 40,
    hit_count_p95: 30, miss_count_p95: 10
)
var set = AdaptiveTextSet.with_site_and_target(policy, prior.site_id, prior.target_profile_id)
expect(set.insert("alpha")).to_be(true)
expect(set.apply_workload_profile(prior)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.contains("alpha")).to_be(true)
set.clear()
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### uses admitted collision pressure for ordered auto storage and keeps values

- Apply an admitted collision sample to a set holding alpha and verify ordered storage keeps its members
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
- Verify a forced hash attribute and a malformed sample are both refused
   - Expected: forced.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply an admitted collision sample to a set holding alpha and verify ordered storage keeps its members")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
val prior = AdaptiveSetWorkloadProfile(
    site_id: "ast://set/collision#stable", target_profile_id: "x86_64-v3",
    sample_count: 2, size_p95: 20, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20,
    hash_probe_count_p95: 100, hash_collision_count_p95: 40
)
var set = AdaptiveTextSet.with_site_and_target(policy, prior.site_id, prior.target_profile_id)
expect(set.insert("alpha")).to_be(true)
expect(set.apply_workload_profile(prior)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.contains("alpha")).to_be(true)
expect(set.remove("alpha")).to_be(true)
set.clear()
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
step("Verify a forced hash attribute and a malformed sample are both refused")
var forced = AdaptiveTextSet.with_attribute(
    policy, prior.site_id, prior.target_profile_id, AdaptiveSetAttribute.Hash)
expect(forced.apply_workload_profile(prior)).to_be(false)
expect(forced.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
var malformed = prior
malformed.hash_collision_count_p95 = -1
var other = AdaptiveTextSet.with_site_and_target(policy, prior.site_id, prior.target_profile_id)
expect(other.apply_workload_profile(malformed)).to_be(false)
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### rejects impossible single-sample workload feedback

- Apply a single-sample profile whose hits and misses cannot add up to its lookups
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply a single-sample profile whose hits and misses cannot add up to its lookups")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
var set = AdaptiveTextSet.with_site_and_target(policy, "ast://set/invalid#stable", "x86_64-v3")
val invalid = AdaptiveSetWorkloadProfile(
    site_id: "ast://set/invalid#stable", target_profile_id: "x86_64-v3",
    sample_count: 1, size_p95: 64, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 10
)
expect(set.apply_workload_profile(invalid)).to_be(false)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### starts linear and promotes only the busy instance

- Create a busy sited set and a quiet one and look keys up until only the busy one reaches the promotion count
   - Expected: busy.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: busy.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: busy.observation().lookups equals `3)  # oracle: three lookups were made (alpha, missing, alpha`
   - Expected: busy.observation().site_id equals `ast://example/main/lookup#stable`
   - Expected: busy.observation().hits equals `2)  # oracle: alpha was found twice`
   - Expected: busy.observation().misses equals `1)  # oracle: missing was absent once`
   - Expected: quiet.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: busy.len() equals `1)  # oracle: only alpha was inserted`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Create a busy sited set and a quiet one and look keys up until only the busy one reaches the promotion count")
var busy = AdaptiveTextSet.with_site(AdaptiveSetProfile(linear_size_limit: 4, lookup_promotion_count: 3, allow_hash: true), "ast://example/main/lookup#stable")
var quiet = AdaptiveTextSet.with_profile(AdaptiveSetProfile(linear_size_limit: 4, lookup_promotion_count: 3, allow_hash: true))
busy.insert("alpha")
quiet.insert("alpha")
expect(busy.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(busy.contains("alpha")).to_be(true)
expect(busy.contains("missing")).to_be(false)
expect(busy.contains("alpha")).to_be(true)
expect(busy.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(busy.observation().lookups).to_equal(3)  # oracle: three lookups were made (alpha, missing, alpha)
expect(busy.observation().site_id).to_equal("ast://example/main/lookup#stable")
expect(busy.observation().hits).to_equal(2)  # oracle: alpha was found twice
expect(busy.observation().misses).to_equal(1)  # oracle: missing was absent once
expect(quiet.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(busy.len()).to_equal(1)  # oracle: only alpha was inserted
```

</details>

#### promotes by size then demotes after removals

- Insert three keys past the size limit and remove two to watch promotion and demotion
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.len() equals `1)  # oracle: removing b and c leaves only a`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Insert three keys past the size limit and remove two to watch promotion and demotion")
var set = AdaptiveTextSet.with_profile(AdaptiveSetProfile(linear_size_limit: 2, lookup_promotion_count: 100, allow_hash: true))
expect(set.insert("a")).to_be(true)
expect(set.insert("b")).to_be(true)
expect(set.insert("c")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.insert("a")).to_be(false)
expect(set.remove("b")).to_be(true)
expect(set.remove("c")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(set.contains("a")).to_be(true)
expect(set.contains("b")).to_be(false)
expect(set.len()).to_equal(1)  # oracle: removing b and c leaves only a
```

</details>

#### honors a per-instance no-hash profile even under pressure

- Apply pressure under a no-hash profile and switch profiles back and forth
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.len() equals `0)  # oracle: clear removes every key`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply pressure under a no-hash profile and switch profiles back and forth")
var set = AdaptiveTextSet.with_profile(AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: false))
set.insert("a")
set.insert("b")
expect(set.contains("a")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
set.set_profile(AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true))
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.contains("b")).to_be(true)
set.set_profile(AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: false))
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(set.contains("a")).to_be(true)
set.set_profile(AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true))
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
set.clear()
expect(set.len()).to_equal(0)  # oracle: clear removes every key
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### does not allocate a hash table for an empty lookup workload

- Look up an absent key in a hash-eligible set that is still empty
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Look up an absent key in a hash-eligible set that is still empty")
var set = AdaptiveTextSet.with_profile(AdaptiveSetProfile(linear_size_limit: 0, lookup_promotion_count: 1, allow_hash: true))
expect(set.contains("absent")).to_be(false)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### normalizes invalid thresholds before selecting storage

- Build a set from a profile with negative and zero thresholds and read the normalized limits
   - Expected: set.profile.linear_size_limit equals `0)  # oracle: a negative size limit is clamped to the minimum of zero`
   - Expected: set.profile.lookup_promotion_count equals `1)  # oracle: a zero promotion count is clamped to the minimum of one`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Build a set from a profile with negative and zero thresholds and read the normalized limits")
var set = AdaptiveTextSet.with_profile(AdaptiveSetProfile(linear_size_limit: -4, lookup_promotion_count: 0, allow_hash: true))
expect(set.profile.linear_size_limit).to_equal(0)  # oracle: a negative size limit is clamped to the minimum of zero
expect(set.profile.lookup_promotion_count).to_equal(1)  # oracle: a zero promotion count is clamped to the minimum of one
expect(set.insert("a")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### uses a matching prior profile without inflating live observations

- Offer a prior for a wrong site, a wrong target and finally the matching site and target
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.observation().lookups equals `0)  # oracle: applying a prior records no live lookup`
   - Expected: set.observation().target_profile_id equals `x86_64-v3`
   - Expected: set.observation().hits equals `1)  # oracle: the one contains(alpha) call after the prior is a live hit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Offer a prior for a wrong site, a wrong target and finally the matching site and target")
var set = AdaptiveTextSet.with_site_and_target(AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true), "ast://module/lookup#stable", "x86_64-v3")
val wrong = AdaptiveSetWorkloadProfile(site_id: "ast://other/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 12, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
expect(set.apply_workload_profile(wrong)).to_be(false)
val wrong_target = AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "aarch64-neon", sample_count: 12, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
expect(set.apply_workload_profile(wrong_target)).to_be(false)
expect(set.insert("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
val matched = AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 12, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
expect(set.apply_workload_profile(matched)).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.observation().lookups).to_equal(0)  # oracle: applying a prior records no live lookup
expect(set.observation().target_profile_id).to_equal("x86_64-v3")
expect(set.contains("alpha")).to_be(true)
expect(set.observation().hits).to_equal(1)  # oracle: the one contains(alpha) call after the prior is a live hit
```

</details>

#### reuses a measured instance only for the same site and target

- Measure one instance by two lookups and take its workload sample
   - Expected: sample.sample_count equals `1)  # oracle: one instance produced one sample`
   - Expected: sample.size_p95 equals `1)  # oracle: one key (alpha) was inserted`
   - Expected: sample.lookup_count_p95 equals `2)  # oracle: two lookups were made (alpha, absent`
   - Expected: sample.hit_count_p95 equals `1)  # oracle: alpha was found`
   - Expected: sample.miss_count_p95 equals `1)  # oracle: absent was not found`
- Replay the sample on a matching instance and then on an instance with a different target
   - Expected: replay.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: replay.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: replay.observation().lookups equals `0)  # oracle: replaying a sample records no live lookup`
   - Expected: other_target.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: replay.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Measure one instance by two lookups and take its workload sample")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 2, allow_hash: true)
var measured = AdaptiveTextSet.with_site_and_target(policy, "ast://module/contains#stable", "x86_64-v3")
measured.insert("alpha")
expect(measured.contains("alpha")).to_be(true)
expect(measured.contains("absent")).to_be(false)
val sample = measured.workload_profile_sample()
expect(sample.sample_count).to_equal(1)  # oracle: one instance produced one sample
expect(sample.size_p95).to_equal(1)  # oracle: one key (alpha) was inserted
expect(sample.lookup_count_p95).to_equal(2)  # oracle: two lookups were made (alpha, absent)
expect(sample.hit_count_p95).to_equal(1)  # oracle: alpha was found
expect(sample.miss_count_p95).to_equal(1)  # oracle: absent was not found
step("Replay the sample on a matching instance and then on an instance with a different target")
var replay = AdaptiveTextSet.with_site_and_target(policy, "ast://module/contains#stable", "x86_64-v3")
expect(replay.apply_workload_profile(sample)).to_be(true)
expect(replay.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
replay.insert("alpha")
expect(replay.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(replay.observation().lookups).to_equal(0)  # oracle: replaying a sample records no live lookup
var other_target = AdaptiveTextSet.with_site_and_target(policy, "ast://module/contains#stable", "aarch64-neon")
expect(other_target.apply_workload_profile(sample)).to_be(false)
expect(other_target.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
replay.clear()
expect(replay.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### changes only the attributed container's physical algorithm

- Switch one attributed set between linear, hash and auto while a second set stays unchanged
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: selected.len() equals `2)  # oracle: alpha and beta were inserted and every switch keeps both`
   - Expected: selected.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Switch one attributed set between linear, hash and auto while a second set stays unchanged")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var selected = AdaptiveTextSet.with_attribute(policy, "ast://module/selected#stable", "x86_64-v3", AdaptiveSetAttribute.Linear)
var other = AdaptiveTextSet.with_attribute(policy, "ast://module/other#stable", "x86_64-v3", AdaptiveSetAttribute.Auto)
selected.insert("alpha")
selected.insert("beta")
other.insert("alpha")
selected.set_attribute(AdaptiveSetAttribute.Hash)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(selected.contains("alpha")).to_be(true)
expect(selected.contains("beta")).to_be(true)
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
selected.set_attribute(AdaptiveSetAttribute.Linear)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(selected.len()).to_equal(2)  # oracle: alpha and beta were inserted and every switch keeps both
expect(selected.contains("beta")).to_be(true)
selected.set_attribute(AdaptiveSetAttribute.Auto)
expect(selected.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### applies a source attribute to one initialized set and preserves profile identity

- Apply a source attribute string to one initialized set and compare it with an unattributed set
   - Expected: selected.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: selected.observation().site_id equals `ast://module/chosen#stable`
   - Expected: selected.observation().target_profile_id equals `x86_64-v3`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Apply a source attribute string to one initialized set and compare it with an unattributed set")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var selected = AdaptiveTextSet.attributed(AdaptiveTextSet.with_site_and_target(policy, "ast://module/chosen#stable", "x86_64-v3"), "ordered")
var other = AdaptiveTextSet.with_site_and_target(policy, "ast://module/other#stable", "x86_64-v3")
selected.insert("alpha")
other.insert("alpha")
expect(selected.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(selected.observation().site_id).to_equal("ast://module/chosen#stable")
expect(selected.observation().target_profile_id).to_equal("x86_64-v3")
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### uses a generated site only when the constructor left the site empty

- Apply a generated site to a set with no site and to a set that already has one
   - Expected: generated.observation().site_id equals `ast://module/generated#stable`
   - Expected: generated.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: explicit.observation().site_id equals `ast://module/explicit#stable`
   - Expected: explicit.observation().target_profile_id equals `x86_64-v3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Apply a generated site to a set with no site and to a set that already has one")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
val generated = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.with_profile(policy), "ordered", "ast://module/generated#stable")
expect(generated.observation().site_id).to_equal("ast://module/generated#stable")
expect(generated.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
val explicit = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.with_site_and_target(policy, "ast://module/explicit#stable", "x86_64-v3"), "linear", "ast://module/generated#stable")
expect(explicit.observation().site_id).to_equal("ast://module/explicit#stable")
expect(explicit.observation().target_profile_id).to_equal("x86_64-v3")
```

</details>

#### keeps explicit linear storage when a prior workload is hot

- Pin linear storage on a set and offer it a hot prior
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Pin linear storage on a set and offer it a hot prior")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 2, allow_hash: true)
var set = AdaptiveTextSet.with_attribute(policy, "ast://module/linear#stable", "x86_64-v3", AdaptiveSetAttribute.Linear)
set.insert("alpha")
val hot = AdaptiveSetWorkloadProfile(site_id: "ast://module/linear#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 100, hit_count_p95: 100, miss_count_p95: 0)
expect(set.apply_workload_profile(hot)).to_be(false)
expect(set.contains("alpha")).to_be(true)
expect(set.contains("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### guards a forced hash attribute with the container's hash policy

- Check hash support against a no-hash and a hash-ready profile and pin hash on the ready one
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Check hash support against a no-hash and a hash-ready profile and pin hash on the ready one")
val no_hash = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: false)
expect(adaptive_set_attribute_supported(no_hash, AdaptiveSetAttribute.Hash)).to_be(false)
expect(adaptive_set_attribute_supported(no_hash, AdaptiveSetAttribute.Ordered)).to_be(true)
val hash_ready = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var set = AdaptiveTextSet.with_attribute(hash_ready, "ast://module/guarded#stable", "x86_64-v3", AdaptiveSetAttribute.Hash)
expect(set.insert("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.remove("alpha")).to_be(true)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
set.clear()
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
set.set_attribute(AdaptiveSetAttribute.Auto)
set.set_profile(no_hash)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### uses hash storage from construction when its attribute forces hash

- Pin hash storage at construction and exercise lookups and inserts
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Pin hash storage at construction and exercise lookups and inserts")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var set = AdaptiveTextSet.with_attribute(policy, "ast://module/forced#stable", "x86_64-v3", AdaptiveSetAttribute.Hash)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.contains("absent")).to_be(false)
expect(set.insert("alpha")).to_be(true)
expect(set.contains("alpha")).to_be(true)
```

</details>

#### captures peak cardinality after the set shrinks

- Insert two keys, remove one and read the peak cardinality
   - Expected: set.len() equals `1)  # oracle: beta was removed, leaving alpha`
   - Expected: set.observation().peak_size equals `2)  # oracle: alpha and beta were present at the peak`
   - Expected: set.workload_profile_sample().size_p95 equals `2)  # oracle: the sample size comes from the peak of two keys`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Insert two keys, remove one and read the peak cardinality")
var set = AdaptiveTextSet.with_site_and_target(AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true), "ast://module/peak#stable", "x86_64-v3")
set.insert("alpha")
set.insert("beta")
expect(set.remove("beta")).to_be(true)
expect(set.len()).to_equal(1)  # oracle: beta was removed, leaving alpha
expect(set.observation().peak_size).to_equal(2)  # oracle: alpha and beta were present at the peak
expect(set.workload_profile_sample().size_p95).to_equal(2)  # oracle: the sample size comes from the peak of two keys
```

</details>

#### retains lifetime workload measurements after clear

- Insert a key, look up a hit and a miss, clear the set and read the lifetime sample
   - Expected: set.len() equals `0)  # oracle: clear removes every key`
   - Expected: set.workload_profile_sample().size_p95 equals `1)  # oracle: the single insert raised the peak to one key`
   - Expected: set.workload_profile_sample().lookup_count_p95 equals `2)  # oracle: two lookups were made (alpha, missing`
   - Expected: set.workload_profile_sample().hit_count_p95 equals `1)  # oracle: alpha was found`
   - Expected: set.workload_profile_sample().miss_count_p95 equals `1)  # oracle: missing was not found`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Insert a key, look up a hit and a miss, clear the set and read the lifetime sample")
var set = AdaptiveTextSet.with_site_and_target(AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true), "ast://module/clear#stable", "x86_64-v3")
set.insert("alpha")
expect(set.contains("alpha")).to_be(true)
expect(set.contains("missing")).to_be(false)
set.clear()
expect(set.len()).to_equal(0)  # oracle: clear removes every key
expect(set.workload_profile_sample().size_p95).to_equal(1)  # oracle: the single insert raised the peak to one key
expect(set.workload_profile_sample().lookup_count_p95).to_equal(2)  # oracle: two lookups were made (alpha, missing)
expect(set.workload_profile_sample().hit_count_p95).to_equal(1)  # oracle: alpha was found
expect(set.workload_profile_sample().miss_count_p95).to_equal(1)  # oracle: missing was not found
```

</details>

#### keeps membership and ordered snapshots across three algorithms

- Fill a linear set and switch it through ordered, hash and linear storage
   - Expected: set.snapshot_values() equals `["alpha", "middle", "zeta"]`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: set.snapshot_values() equals `["alpha", "middle", "zeta"]`
   - Expected: set.snapshot_values() equals `["middle", "zeta"]`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: set.snapshot_values() equals `["middle", "zeta"]`
   - Expected: set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: set.snapshot_values() equals `["middle", "zeta"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Fill a linear set and switch it through ordered, hash and linear storage")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: false)
var set = AdaptiveTextSet.with_attribute(policy, "ast://module/ordered#stable", "x86_64-v3", AdaptiveSetAttribute.Linear)
set.insert("zeta")
set.insert("alpha")
set.insert("middle")
expect(set.snapshot_values()).to_equal(["alpha", "middle", "zeta"])
set.set_attribute(AdaptiveSetAttribute.Ordered)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(set.snapshot_values()).to_equal(["alpha", "middle", "zeta"])
expect(set.insert("middle")).to_be(false)
expect(set.remove("alpha")).to_be(true)
expect(set.contains("alpha")).to_be(false)
expect(set.snapshot_values()).to_equal(["middle", "zeta"])
set.set_profile(AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true))
set.set_attribute(AdaptiveSetAttribute.Hash)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(set.snapshot_values()).to_equal(["middle", "zeta"])
set.set_attribute(AdaptiveSetAttribute.Linear)
expect(set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(set.snapshot_values()).to_equal(["middle", "zeta"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 20 |
| Active scenarios | 20 |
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
- `REQ-PSC-004`
- `REQ-PSC-005.`
- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8ca9f6eac5d54b5f92858fbe9f31f83d04d77fb6839aa3a15f9a2ff1c7f3518c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8ca9f6eac5d54b5f92858fbe9f31f83d04d77fb6839aa3a15f9a2ff1c7f3518c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8ca9f6eac5d54b5f92858fbe9f31f83d04d77fb6839aa3a15f9a2ff1c7f3518c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_text_set_spec.spl
mirror: src/collections/adaptive_text_set_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_text_set_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_text_set_spec.spl:44:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'moves an auto hash set to ordered after a live collision window' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_text_set_spec.spl:70:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'uses ordered storage for a hot no-hash profile and retains membership' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_text_set_spec.spl:87:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'uses admitted collision pressure for ordered auto storage and keeps values' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
