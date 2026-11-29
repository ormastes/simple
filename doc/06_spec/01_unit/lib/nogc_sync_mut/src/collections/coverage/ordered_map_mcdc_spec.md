# ordered_map_mcdc_spec

> OrderedMap is the balanced (AVL) generic map behind the ordered representation of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ordered_map_mcdc_spec

OrderedMap is the balanced (AVL) generic map behind the ordered representation of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/ordered_map_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
OrderedMap is the balanced (AVL) generic map behind the ordered representation of
the adaptive containers: slots live in parallel arrays, removed slots are reused,
and every update records its comparison count. Readers are collection authors who
need the insertion, replacement, removal and traversal contracts pinned.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/ordered_map_mcdc_spec.spl
## Compatibility and limitations
Keys without a native order (NaN) and an Eq/Ord disagreement end in a panic, which a
spec cannot assert; the unbounded minimum-search loop and the 28-bit capacity guard
have no reachable false or true side.
## Verification guidance and troubleshooting
A RED height scenario means a rotation was skipped; a RED slot-count scenario means
removed slots are no longer reused.

## Scenarios

### Ordered map operations

#### starts empty

- Create an empty map
- Verify the empty state
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.len() equals `0`
   - Expected: map.keys() equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Create an empty map")
val map: OrderedMap<i64, text> = OrderedMap.new()
step("Verify the empty state")
expect(map.len()).to_equal(0)
expect(map.is_empty()).to_be(true)
expect(map.keys()).to_equal([])
expect(map.get(1).is_none()).to_be(true)
expect(map.contains_key(1)).to_be(false)
```

</details>

#### inserts, replaces and aliases insert to put

- Put a key, replace it, and use the insert alias
- Verify novelty, replacement and values
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: map.get(2) equals `Some("b")`
   - Expected: map.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Put a key, replace it, and use the insert alias")
var map: OrderedMap<i64, text> = OrderedMap.new()
val first = map.put(2, "a")
val again = map.put(2, "b")
val alias = map.insert(1, "c")
step("Verify novelty, replacement and values")
expect(first).to_be(true)  # oracle: key 2 is new
expect(again).to_be(false)  # oracle: key 2 is replaced
expect(alias).to_be(true)
expect(map.get(2)).to_equal(Some("b"))
expect(map.len()).to_equal(2)
expect(map.update_comparisons()).to_be_greater_than(0)
```

</details>

#### stays logarithmically shallow for sorted inserts

- Insert 256 ascending keys
- Verify the height and the lookup cost
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 256 ascending keys")
var map: OrderedMap<i64, text> = OrderedMap.new()
for i in 0..256:
    map.put(i, "x")
step("Verify the height and the lookup cost")
expect(map.tree_height()).to_be_less_than(12)  # oracle: AVL height is at most 1.44 log2(257), under 12
expect(map.lookup_comparisons(255)).to_be_less_than(30)
```

</details>

#### traverses keys, values and entries in key order

- Insert 3, 1, 2
- Verify the three traversals agree
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: map.keys() equals `[1, 2, 3]`
   - Expected: map.values() equals `["v1", "v2", "v3"]`
   - Expected: map.entries()[2].key equals `3`
   - Expected: map.entries()[0].value equals `v1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 3, 1, 2")
val map = build([3, 1, 2])
step("Verify the three traversals agree")
expect(map.keys()).to_equal([1, 2, 3])
expect(map.values()).to_equal(["v1", "v2", "v3"])
expect(map.entries()[2].key).to_equal(3)
expect(map.entries()[0].value).to_equal("v1")
```

</details>

#### removes leaf, one-child and two-child nodes and reuses slots

- Build a seven-key tree and remove a leaf, a node with children, the root and an absent key
- Verify returned values, order and slot reuse
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: leaf equals `Some("v1")`
   - Expected: inner equals `Some("v2")`
   - Expected: root equals `Some("v4")`
   - Expected: map.keys() equals `[3, 5, 6, 7, 10]`
   - Expected: map.allocated_slots() equals `slots)  # oracle: the freed slot is reused, so no growth`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Build a seven-key tree and remove a leaf, a node with children, the root and an absent key")
var map = build([4, 2, 6, 1, 3, 5, 7])
val slots = map.allocated_slots()
val leaf = map.remove(1)
val inner = map.remove(2)
val root = map.remove(4)
val absent = map.remove(99)
map.put(10, "v10")
step("Verify returned values, order and slot reuse")
expect(leaf).to_equal(Some("v1"))
expect(inner).to_equal(Some("v2"))
expect(root).to_equal(Some("v4"))
expect(absent.is_none()).to_be(true)
expect(map.keys()).to_equal([3, 5, 6, 7, 10])
expect(map.allocated_slots()).to_equal(slots)  # oracle: the freed slot is reused, so no growth
```

</details>

#### removes down to empty and clears

- Remove every key of a small map, refill and clear
- Verify the empty state after each
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: emptied equals `0`
   - Expected: map.len() equals `0`
   - Expected: map.allocated_slots() equals `0)  # oracle: clear drops every slot`
   - Expected: map.tree_height() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Remove every key of a small map, refill and clear")
var map = build([2, 1, 3])
map.remove(1)
map.remove(2)
map.remove(3)
val emptied = map.len()
map.put(5, "x")
map.clear()
step("Verify the empty state after each")
expect(emptied).to_equal(0)
expect(map.len()).to_equal(0)
expect(map.allocated_slots()).to_equal(0)  # oracle: clear drops every slot
expect(map.tree_height()).to_equal(0)
```

</details>

#### rebalances after removals that unbalance either side

- Remove from the right subtree repeatedly, then from the left subtree repeatedly
- Verify the remaining count and a shallow height
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: map.len() equals `16)  # oracle: 64 minus 32 minus 16`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Remove from the right subtree repeatedly, then from the left subtree repeatedly")
var map: OrderedMap<i64, text> = OrderedMap.new()
for i in 0..64:
    map.put(i, "x")
for i in 32..64:
    map.remove(i)
for i in 0..16:
    map.remove(i)
step("Verify the remaining count and a shallow height")
expect(map.len()).to_equal(16)  # oracle: 64 minus 32 minus 16
expect(map.tree_height()).to_be_less_than(7)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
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

- Canonical SPipe generation for source `829c9fc9c0b662eab40be3852b81fab4b9cc3f789d69726780dd6b3cbcc8d73b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `829c9fc9c0b662eab40be3852b81fab4b9cc3f789d69726780dd6b3cbcc8d73b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `829c9fc9c0b662eab40be3852b81fab4b9cc3f789d69726780dd6b3cbcc8d73b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/ordered_map_mcdc_spec.spl
mirror: src/collections/coverage/ordered_map_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/ordered_map_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/ordered_map_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
src/collections/coverage/ordered_map_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 6 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
<!-- sspec-maintain:scorecard:end -->
