# adaptive_map_unorderable_mcdc_spec

> Some keys equal themselves but have no native order: an array of integers, such as

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_map_unorderable_mcdc_spec

Some keys equal themselves but have no native order: an array of integers, such as

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_unorderable_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Some keys equal themselves but have no native order: an array of integers, such as
the 16-entry glyph rows returned by rt_gui_get_glyph_8x16, is one. AdaptiveMap must
keep such keys in arrival order, refuse ordered storage for them under auto, and
clean its bookkeeping when the last of them is removed. Readers are collection
authors who change the unorderable-key fallback.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_unorderable_mcdc_spec.spl
## Compatibility and limitations
An ordered pin over such a key panics; the panic itself is left to the expect-panic
matcher and is not asserted here.
## Verification guidance and troubleshooting
A RED scenario prints the key order; a surprising sorted order means the fallback list
was dropped too early.

## Scenarios

### Adaptive map with keys that have no native order

#### recognises an integer array as an unusable ordered key

- Ask whether an integer array can be an ordered key
- Verify it cannot


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Ask whether an integer array can be an ordered key")
val usable = ordered_key_native_usable([1, 2])
step("Verify it cannot")
expect(usable).to_be(false)  # oracle: arrays have no native comparison
```

</details>

#### keeps arrival order, replaces in place, and drops the fallback with the last such key

- Insert three arrays, replace one, then remove them one by one
- Verify arrival order, the replacement and the emptied map
   - Expected: order equals `[[3], [1], [2]])  # oracle: arrival order, not sorted`
   - Expected: entries[1].value equals `11`
   - Expected: first equals `Some(11)`
   - Expected: second equals `Some(30)`
   - Expected: third equals `Some(20)`
   - Expected: map.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert three arrays, replace one, then remove them one by one")
var map: AdaptiveMap<[i64], i64> = AdaptiveMap.with_profile(small())
map.put([3], 30)
map.put([1], 10)
map.put([2], 20)
val replaced = map.put([1], 11)
val order = map.keys()
val entries = map.entries()
val first = map.remove([1])
val second = map.remove([3])
val third = map.remove([2])
step("Verify arrival order, the replacement and the emptied map")
expect(replaced).to_be(false)  # oracle: [1] was already present
expect(order).to_equal([[3], [1], [2]])  # oracle: arrival order, not sorted
expect(entries[1].value).to_equal(11)
expect(first).to_equal(Some(11))
expect(second).to_equal(Some(30))
expect(third).to_equal(Some(20))
expect(map.len()).to_equal(0)
```

</details>

#### clears the ordered rejection only when the last unorderable key is gone

- Build a sited auto map, prefer ordered from a prior, then remove the keys
- Verify the rejection tracks the remaining keys


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Build a sited auto map, prefer ordered from a prior, then remove the keys")
var map = sited()
map.put([1], 1)
map.put([2], 2)
map.apply_workload_profile(ordered_prior())
val rejected = map.ordered_key_rejected
val algorithm = map.selected_algorithm()
map.remove([1])
val still_rejected = map.ordered_key_rejected
map.remove([2])
step("Verify the rejection tracks the remaining keys")
expect(rejected).to_be(true)  # oracle: an unorderable key blocks ordered storage under auto
expect(algorithm).to_not_equal(AdaptiveSetAlgorithm.Ordered)
expect(still_rejected).to_be(true)  # oracle: [2] still blocks it
expect(map.ordered_key_rejected).to_be(false)
```

</details>

#### answers frozen lookups for unorderable keys from every representation

- Freeze a linear and a hash map holding arrays
- Verify present and absent probes
   - Expected: frozen_linear.get([1]) equals `Some(10)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Freeze a linear and a hash map holding arrays")
var linear: AdaptiveMap<[i64], i64> = AdaptiveMap.with_profile(small())
linear.put([1], 10)
var hash: AdaptiveMap<[i64], i64> = AdaptiveMap.with_profile(small())
hash.set_attribute(AdaptiveSetAttribute.Hash)
hash.put([2], 20)
val frozen_linear = linear.frozen_lookup()
val frozen_hash = hash.frozen_lookup()
step("Verify present and absent probes")
expect(frozen_linear.get([1])).to_equal(Some(10))
expect(frozen_hash.contains_key([2])).to_be(true)
expect(frozen_hash.contains_key([9])).to_be(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2cb31c7d07847e22318c1ae33aed8d4fc8fdb1278f9e0e7d94a84e05e0789346`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2cb31c7d07847e22318c1ae33aed8d4fc8fdb1278f9e0e7d94a84e05e0789346`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2cb31c7d07847e22318c1ae33aed8d4fc8fdb1278f9e0e7d94a84e05e0789346`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **90/100**; effective score: **90/100**; blockers: **0**.

SSpec documentization score: 90/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_unorderable_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_map_unorderable_mcdc_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=80
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_map_unorderable_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
src/collections/coverage/adaptive_map_unorderable_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_map_unorderable_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/adaptive_map_unorderable_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
