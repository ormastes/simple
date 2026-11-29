# Embedded collection feedback admission

> Executable contract of embedded collection feedback admission. An attributed

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Embedded collection feedback admission

Executable contract of embedded collection feedback admission. An attributed

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_profile_admission_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract of embedded collection feedback admission. An attributed
container checks the embedded sample for its own declaration site and target
before choosing storage. A forced attribute remains authoritative after a valid
sample, while `auto` can use the same sample to start in hash storage. The spec
is written for the adaptive-collection and profile-feedback maintainers who own
`adaptive_text_set.spl`, `adaptive_text_map.spl`, `adaptive_map.spl` and the
sample admission check `adaptive_set_workload_profile_matches`.
Requirements: REQ-PSC-001, REQ-PSC-004, REQ-PSC-005.
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_profile_admission_spec.spl
1. Admit a valid exact-site sample before a forced `linear` choice on text and
   generic containers; every instance stays linear and keeps its members.
2. Let the same hot sample drive an `auto` text set and generic map into hash
   storage before any insertion.
3. Reject stale site or target identities, including empty identities.
4. Reject impossible counts: hits above the lookups, hits and misses that cannot
   add up for a single sample, zero samples, and an incomplete or contradictory
   hash probe and collision pair.
5. Accept independent p95 hit and miss marginals across several samples without
   requiring their sum to equal the p95 lookup marginal.
## Compatibility and limitations
The spec carries the in-development tag: it tracks the merge fallout recorded in
doc/08_tracking/bug/pr1870_pr1830_unreviewed_merge_fallout_2026-09-28.md and is
skipped in whole-suite runs. A companion system scenario checks that a forced
attributed program stops before its sentinel when embedded feedback names
another site or target, in both interpreter and native execution; this unit
spec covers only the admission decision itself.
## Verification guidance and troubleshooting
A forced container that changes storage after a valid sample means the source
attribute lost authority. An `auto` container that stays linear after a valid
hot sample means the sample was wrongly refused. A sample that matches for the
wrong site or target, or with impossible counts, means admission is too lax and
could feed stale feedback into storage choice.

## Scenarios

### embedded collection profile admission

#### should admit a valid exact-site sample before a forced choice

- Prepare a measured sample for one collection site and target
- Apply an explicit linear attribute to text and generic containers
   - Expected: text_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: text_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: generic_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: generic_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: text_map.get("seven") ?? "" equals `value`
   - Expected: generic_map.get(7) ?? "" equals `value`


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-004 REQ-PSC-005
step("Prepare a measured sample for one collection site and target")
val prior = hot_profile()
expect(adaptive_set_workload_profile_matches(
    prior, prior.site_id, prior.target_profile_id)).to_be(true)
step("Apply an explicit linear attribute to text and generic containers")
var text_set = AdaptiveTextSet.attributed_with_prior_at_site(
    AdaptiveTextSet.new(), "linear", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
var text_map = AdaptiveTextMap.attributed_with_prior_at_site(
    AdaptiveTextMap.new(), "linear", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
var generic_set: AdaptiveSet<i64> = AdaptiveSet.attributed_with_prior_at_site(
    AdaptiveSet.new(), "linear", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
var generic_map: AdaptiveMap<i64, text> = AdaptiveMap.attributed_with_prior_at_site(
    AdaptiveMap.new(), "linear", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
expect(text_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(text_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(generic_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(generic_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(text_set.insert("seven")).to_be(true)
expect(text_map.put("seven", "value")).to_be(true)
expect(generic_set.insert(7)).to_be(true)
expect(generic_map.put(7, "value")).to_be(true)
expect(text_set.contains("seven")).to_be(true)
expect(text_map.get("seven") ?? "").to_equal("value")
expect(generic_set.contains(7)).to_be(true)
expect(generic_map.get(7) ?? "").to_equal("value")
```

</details>

#### should let an exact-site hot sample select actual auto storage

- Prepare a hot workload with valid counts
- Construct an attributed auto text set and generic map
   - Expected: text_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: generic_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-004 REQ-PSC-005
step("Prepare a hot workload with valid counts")
val prior = hot_profile()
step("Construct an attributed auto text set and generic map")
val text_set = AdaptiveTextSet.attributed_with_prior_at_site(
    AdaptiveTextSet.new(), "auto", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
val generic_map: AdaptiveMap<i64, text> = AdaptiveMap.attributed_with_prior_at_site(
    AdaptiveMap.new(), "auto", prior.site_id, prior.target_profile_id,
    prior.sample_count, prior.size_p95, prior.lookup_count_p95,
    prior.hit_count_p95, prior.miss_count_p95,
    prior.hash_probe_count_p95, prior.hash_collision_count_p95)
expect(text_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(generic_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### should reject stale site and target identities

- Compare a valid sample against a different declaration and target


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004 REQ-PSC-005
step("Compare a valid sample against a different declaration and target")
val prior = hot_profile()
expect(adaptive_set_workload_profile_matches(
    prior, "ast://profile/other#stable", prior.target_profile_id)).to_be(false)
expect(adaptive_set_workload_profile_matches(
    prior, prior.site_id, "aarch64-neon")).to_be(false)
expect(adaptive_set_workload_profile_matches(prior, "", prior.target_profile_id)).to_be(false)
expect(adaptive_set_workload_profile_matches(prior, prior.site_id, "")).to_be(false)
```

</details>

#### should reject impossible counts and incomplete hash metrics

- Corrupt independently checked fields of a measured sample


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004 REQ-PSC-005
step("Corrupt independently checked fields of a measured sample")
val prior = hot_profile()
var impossible = prior
impossible.hit_count_p95 = 129
expect(adaptive_set_workload_profile_matches(
    impossible, prior.site_id, prior.target_profile_id)).to_be(false)
impossible = prior
impossible.hit_count_p95 = 101
expect(adaptive_set_workload_profile_matches(
    impossible, prior.site_id, prior.target_profile_id)).to_be(false)
impossible = prior
impossible.sample_count = 0
expect(adaptive_set_workload_profile_matches(
    impossible, prior.site_id, prior.target_profile_id)).to_be(false)
impossible = prior
impossible.hash_probe_count_p95 = 64
expect(adaptive_set_workload_profile_matches(
    impossible, prior.site_id, prior.target_profile_id)).to_be(false)
impossible.hash_collision_count_p95 = 65
expect(adaptive_set_workload_profile_matches(
    impossible, prior.site_id, prior.target_profile_id)).to_be(false)
```

</details>

#### should accept a multi-sample distribution without false additive equality

- Use independent p95 marginals from two valid samples


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Use independent p95 marginals from two valid samples")
var prior = hot_profile()
prior.sample_count = 2
prior.hit_count_p95 = 90
prior.miss_count_p95 = 30
expect(adaptive_set_workload_profile_matches(
    prior, prior.site_id, prior.target_profile_id)).to_be(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-004`
- `REQ-PSC-005`
- `REQ-PSC-005.`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `419bcef04828a2dd94b3b1461b1a5fdae8480ae360a059a1d3792342b3b590b0`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `419bcef04828a2dd94b3b1461b1a5fdae8480ae360a059a1d3792342b3b590b0`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `419bcef04828a2dd94b3b1461b1a5fdae8480ae360a059a1d3792342b3b590b0`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_profile_admission_spec.spl
mirror: src/collections/adaptive_profile_admission_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_profile_admission_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_profile_admission_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should admit a valid exact-site sample before a forced choice' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_profile_admission_spec.spl:108:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should let an exact-site hot sample select actual auto storage' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_profile_admission_spec.spl:126:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should reject stale site and target identities' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
