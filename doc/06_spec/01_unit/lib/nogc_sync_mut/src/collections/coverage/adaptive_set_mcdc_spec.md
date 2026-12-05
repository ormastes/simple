# adaptive_set_mcdc_spec

> AdaptiveSet is a generic set facade over AdaptiveMap with a stored bool, so it

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_set_mcdc_spec

AdaptiveSet is a generic set facade over AdaptiveMap with a stored bool, so it

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
AdaptiveSet is a generic set facade over AdaptiveMap with a stored bool, so it
has one physical copy of each key and the same algorithm selection as the map.
Readers are collection authors who need every facade entry point to forward to
the map without changing its meaning.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_mcdc_spec.spl
## Compatibility and limitations
The facade has no decision of its own; its removal result is derived from the size delta.
## Verification guidance and troubleshooting
A RED scenario means a facade method stopped forwarding to the inner map or the
inner copy was not written back after a mutating call.

## Scenarios

### Adaptive set facade

#### inserts, tests and removes keys and reports novelty and presence

- Insert 5 twice and 7 once into a default set
- Verify novelty, membership, length and removal results
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: set.len() equals `2)  # oracle: keys 5 and 7`
   - Expected: set.snapshot_values() equals `[7]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 5 twice and 7 once into a default set")
var set: AdaptiveSet<i64> = AdaptiveSet.new()
val first = set.insert(5)
val again = set.insert(5)
val other = set.insert(7)
step("Verify novelty, membership, length and removal results")
expect(first).to_be(true)  # oracle: 5 is new on the first insert
expect(again).to_be(false)  # oracle: second insert is a duplicate
expect(other).to_be(true)
expect(set.len()).to_equal(2)  # oracle: keys 5 and 7
expect(set.contains(5)).to_be(true)
expect(set.contains(6)).to_be(false)
expect(set.remove(5)).to_be(true)
expect(set.remove(5)).to_be(false)  # oracle: already removed, size does not change
expect(set.snapshot_values()).to_equal([7])
```

</details>

#### clears the set and reports profiling and linear scan counters

- Insert two keys, scan for one, switch profiling off and clear
- Verify the counters before the clear and the empty set after it
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: comparisons equals `2)  # oracle: key 2 is the second linear entry`
   - Expected: observed equals `1`
   - Expected: sample equals `2)  # oracle: peak size`
   - Expected: set.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert two keys, scan for one, switch profiling off and clear")
var set: AdaptiveSet<i64> = AdaptiveSet.with_profile(small())
set.insert(1)
set.insert(2)
set.contains(2)
val comparisons = set.linear_lookup_comparisons()
val observed = set.observation().lookups
val sample = set.workload_profile_sample().size_p95
set.set_profiling(false)
val enabled = set.profiling_enabled()
set.clear()
step("Verify the counters before the clear and the empty set after it")
expect(comparisons).to_equal(2)  # oracle: key 2 is the second linear entry
expect(observed).to_equal(1)
expect(sample).to_equal(2)  # oracle: peak size
expect(enabled).to_be(false)
expect(set.len()).to_equal(0)
```

</details>

#### builds with profiling, site and target, and applies attributes

- Build sets through the profiling, site and attribute constructors
- Verify profiling, attribute and the algorithm each selects
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: hash.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: hash.algorithm_attribute() equals `AdaptiveSetAttribute.Hash`
   - Expected: ordered.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: prior.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: 40 lookups exceed the promotion count 4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Build sets through the profiling, site and attribute constructors")
val on: AdaptiveSet<i64> = AdaptiveSet.with_profiling(small(), true)
val sited: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(small(), "ast://set#1", "t")
val hash = AdaptiveSet.attributed(AdaptiveSet.with_profile(small()), "hash")
val ordered = AdaptiveSet.attributed_at_site(AdaptiveSet.with_profile(small()), "ordered", "ast://set#2")
val prior = AdaptiveSet.attributed_with_prior_at_site(sited, "auto", "ast://set#1", "t", 1, 1, 40, 40, 0, -1, -1)
step("Verify profiling, attribute and the algorithm each selects")
expect(on.profiling_enabled()).to_be(true)
expect(hash.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(hash.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Hash)
expect(ordered.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(prior.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: 40 lookups exceed the promotion count 4
```

</details>

#### changes attribute, profile and prior on an existing set

- Pin hash, change the profile, then apply a prior to a sited auto set
- Verify the pin survives and the prior is accepted
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: set.algorithm_attribute() equals `AdaptiveSetAttribute.Hash`
   - Expected: sited.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Pin hash, change the profile, then apply a prior to a sited auto set")
var set: AdaptiveSet<i64> = AdaptiveSet.with_profile(small())
set.set_attribute(AdaptiveSetAttribute.Hash)
set.set_profile(small())
var sited: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(small(), "ast://set#1", "t")
val applied = sited.apply_workload_profile(heavy_prior())
step("Verify the pin survives and the prior is accepted")
expect(set.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Hash)
expect(applied).to_be(true)
expect(sited.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### offers a read-only frozen view

- Freeze a two-key set and read from it
- Verify membership and size without touching the owner
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: frozen.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Freeze a two-key set and read from it")
var set: AdaptiveSet<i64> = AdaptiveSet.with_profile(small())
set.insert(1)
set.insert(2)
val frozen = set.frozen_lookup()
step("Verify membership and size without touching the owner")
expect(frozen.contains(2)).to_be(true)
expect(frozen.contains(3)).to_be(false)
expect(frozen.len()).to_equal(2)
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

- `REQ-PSC-002`
- `REQ-PSC-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `c72926a8ffd382f021435b5ee2d5d9613ff6e5c959edaa1b1e8990a035674bea`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `c72926a8ffd382f021435b5ee2d5d9613ff6e5c959edaa1b1e8990a035674bea`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `c72926a8ffd382f021435b5ee2d5d9613ff6e5c959edaa1b1e8990a035674bea`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_set_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_set_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_set_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_set_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
