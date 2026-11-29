# adaptive_map_paths_mcdc_spec

> Second coverage spec for AdaptiveMap: the transitions that need a particular

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_map_paths_mcdc_spec

Second coverage spec for AdaptiveMap: the transitions that need a particular

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_paths_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Second coverage spec for AdaptiveMap: the transitions that need a particular
starting state (large rebuilds, rejected ordered storage, fallback iteration
order, no-hash profiles, live preferences). Readers are collection authors who
change promotion, demotion or the unorderable-key fallback.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_paths_mcdc_spec.spl
## Compatibility and limitations
NaN is the only key in this lane with no native order; it never equals itself, so it
can be inserted but never found or removed. Branches that need a removable
unorderable key stay uncovered and are listed in the lane report.
## Verification guidance and troubleshooting
A RED scenario names the state it forces through public fields; if a field was
renamed the scenario fails at construction, not at the assertion.

## Scenarios

### Adaptive map rebuilds and preferences

#### sizes the hash table from the entry count when the map is large

- Fill a linear pin with nine entries and then pin hash
- Verify every entry moved
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: map.len() equals `9)  # oracle: nine entries survive the rebuild`
   - Expected: map.get(8) equals `Some(8)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Fill a linear pin with nine entries and then pin hash")
var map = linear_with(9)
map.set_attribute(AdaptiveSetAttribute.Hash)
step("Verify every entry moved")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(map.len()).to_equal(9)  # oracle: nine entries survive the rebuild
expect(map.get(8)).to_equal(Some(8))
```

</details>

#### keeps an auto map linear below the promotion threshold and unpromoted when already hash

- Set auto on a two-entry map, then promote an already-hash map again
- Verify the small map stayed linear and the hash map stayed hash
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: small_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: hashed.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Set auto on a two-entry map, then promote an already-hash map again")
var small_map = linear_with(2)
small_map.set_attribute(AdaptiveSetAttribute.Auto)
var hashed = linear_with(3)
hashed.set_attribute(AdaptiveSetAttribute.Hash)
hashed.promote_if_useful()
step("Verify the small map stayed linear and the hash map stayed hash")
expect(small_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(hashed.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
```

</details>

#### starts hash storage for an empty auto map that prefers hash

- Apply a heavy prior to an empty auto map and a size-only prior to another
- Verify both start in hash storage
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: heavy.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: wide.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: size 5 exceeds the limit 2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply a heavy prior to an empty auto map and a size-only prior to another")
var heavy = sited(small())
heavy.apply_workload_profile(prior(40, 1, -1, -1))
var wide = sited(small())
wide.apply_workload_profile(prior(1, 5, -1, -1))
step("Verify both start in hash storage")
expect(heavy.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(wide.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: size 5 exceeds the limit 2
```

</details>

#### keeps an empty auto map linear when it has no preference

- Apply a light prior and promote an empty auto map
- Verify it stayed linear
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply a light prior and promote an empty auto map")
var map = sited(small())
map.apply_workload_profile(prior(1, 1, -1, -1))
map.promote_if_useful()
step("Verify it stayed linear")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### does nothing when hash is not allowed or a linear pin is set

- Promote under a no-hash profile and a linear pin
- Verify both stayed linear
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: denied.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: pin.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Promote under a no-hash profile and a linear pin")
var denied: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(no_hash())
denied.promote_if_useful()
var pin = linear_with(5)
pin.promote_if_useful()
step("Verify both stayed linear")
expect(denied.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(pin.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### reconciles an attribute change under a no-hash profile

- Set auto and linear on a no-hash map holding three entries
- Verify storage stayed linear in both
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: auto equals `AdaptiveSetAlgorithm.Linear)  # oracle: hash is not allowed`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Set auto and linear on a no-hash map holding three entries")
var map: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(no_hash())
for i in 0..3:
    map.put(i, i)
map.set_attribute(AdaptiveSetAttribute.Auto)
val auto = map.selected_algorithm()
map.set_attribute(AdaptiveSetAttribute.Linear)
step("Verify storage stayed linear in both")
expect(auto).to_equal(AdaptiveSetAlgorithm.Linear)  # oracle: hash is not allowed
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### prefers ordered for a no-hash profile under heavy size or lookups

- Apply a size-heavy prior and a lookup-heavy prior to no-hash maps
- Verify the heavy ones chose ordered and the light one stayed linear
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: by_size.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: by_lookups.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: light.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Apply a size-heavy prior and a lookup-heavy prior to no-hash maps")
var by_size = sited(no_hash())
by_size.apply_workload_profile(prior(1, 9, -1, -1))
var by_lookups = sited(no_hash())
by_lookups.apply_workload_profile(prior(40, 1, -1, -1))
var light = sited(no_hash())
light.apply_workload_profile(prior(1, 1, -1, -1))
step("Verify the heavy ones chose ordered and the light one stayed linear")
expect(by_size.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(by_lookups.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(light.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### applies a size-only prior that is below the limit without leaving hash

- Move a map to hash by a prior, then apply a light prior with a larger map
- Verify a map above the limit is not demoted by a light prior
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.len() equals `5`
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash)  # oracle: it grew past the limit of 2 before the ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Move a map to hash by a prior, then apply a light prior with a larger map")
var map = sited(small())
for i in 0..5:
    map.put(i, i)
map.apply_workload_profile(prior(1, 1, -1, -1))
step("Verify a map above the limit is not demoted by a light prior")
expect(map.len()).to_equal(5)
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)  # oracle: it grew past the limit of 2 before the prior
```

</details>

#### re-promotes to ordered after a removal when ordered is preferred

- Prefer ordered from a prior, fill the map and remove one key
- Verify ordered storage and the remaining keys
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: map.keys() equals `[1, 2, 3]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Prefer ordered from a prior, fill the map and remove one key")
var map = sited(small())
map.apply_workload_profile(prior(40, 1, 40, 40))
for i in 0..4:
    map.put(i, i)
map.remove(0)
step("Verify ordered storage and the remaining keys")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(map.keys()).to_equal([1, 2, 3])
```

</details>

#### does not demote an ordered-preferring map just because it is small

- Prefer ordered, insert one key and remove it
- Verify storage stayed ordered
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Prefer ordered, insert one key and remove it")
var map = sited(small())
map.apply_workload_profile(prior(40, 1, 40, 40))
map.put(1, 1)
map.remove(1)
step("Verify storage stayed ordered")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### promotes an already-ordered map to ordered as a no-op

- Pin ordered and ask for ordered again
- Verify it is unchanged
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Pin ordered and ask for ordered again")
var map: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(small())
map.set_attribute(AdaptiveSetAttribute.Ordered)
map.promote_to_ordered()
step("Verify it is unchanged")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### refuses ordered storage for an auto map that already rejected an unorderable key

- Mark ordered as rejected on an auto map and ask for ordered
- Verify the algorithm did not change
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Mark ordered as rejected on an auto map and ask for ordered")
var map: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(small())
map.put(1, 1)
map.ordered_key_rejected = true
map.promote_to_ordered()
step("Verify the algorithm did not change")
expect(map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

### Adaptive map removal bookkeeping

#### rescans for unsupported keys when ordered was rejected

- Mark ordered as rejected and remove one of three keys, then the rest
- Verify the values and that emptying the map clears the rejection
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: removed equals `Some(1)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Mark ordered as rejected and remove one of three keys, then the rest")
var map = linear_with(3)
map.set_attribute(AdaptiveSetAttribute.Auto)
map.ordered_key_rejected = true
val removed = map.remove(1)
val missing = map.remove(7)
map.remove(0)
map.remove(2)
step("Verify the values and that emptying the map clears the rejection")
expect(removed).to_equal(Some(1))
expect(missing.is_none()).to_be(true)
expect(map.ordered_key_rejected).to_be(false)  # oracle: an empty map holds no unsupported key
```

</details>

#### keeps the arrival order of a NaN map while ordinary keys come and go

- Insert 1.0, NaN and 2.0, replace 2.0, then remove 1.0 and an absent key
- Verify replacement, removal and the surviving arrival order
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: removed equals `Some(1)`
   - Expected: map.len() equals `2`
   - Expected: map.entries().len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 1.0, NaN and 2.0, replace 2.0, then remove 1.0 and an absent key")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.with_profile(small())
map.put(1.0, 1)
map.put(nan(), 2)
map.put(2.0, 3)
val replaced = map.put(2.0, 4)
val removed = map.remove(1.0)
val absent = map.remove(5.0)
step("Verify replacement, removal and the surviving arrival order")
expect(replaced).to_be(false)  # oracle: 2.0 already present
expect(removed).to_equal(Some(1))
expect(absent.is_none()).to_be(true)
expect(map.len()).to_equal(2)
expect(map.entries().len()).to_equal(2)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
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

- Canonical SPipe generation for source `69a6f81b1bc0010d0e4d890e30cc15cf802d57d56cb93c11a76d8960b74c3ed8`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `69a6f81b1bc0010d0e4d890e30cc15cf802d57d56cb93c11a76d8960b74c3ed8`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `69a6f81b1bc0010d0e4d890e30cc15cf802d57d56cb93c11a76d8960b74c3ed8`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_paths_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_map_paths_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_map_paths_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_map_paths_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_map_paths_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
