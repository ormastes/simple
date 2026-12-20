# ordered_map_spec

> Executable contract for `OrderedMap<K, V>`, the generic AVL-backed ordered map

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ordered_map_spec

Executable contract for `OrderedMap<K, V>`, the generic AVL-backed ordered map

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/ordered_map_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract for `OrderedMap<K, V>`, the generic AVL-backed ordered map
in `src/lib/nogc_sync_mut/src/collections/ordered_map.spl`, written for the
collections maintainers who own the ordered representation behind the adaptive
containers (REQ-PSC-002 runtime equivalence across representations). The spec
pins key ordering for integer, wide-integer and text keys, rotation and
rebalancing, insert versus replace reporting, bounded comparison counts,
removal with a nil optional payload, and slot reuse after removal.
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/ordered_map_spec.spl
Each scenario builds a fresh map, fills it through `put`, and reads the result
back through `keys`, `get`, `len`, `tree_height`, `update_comparisons`,
`lookup_comparisons` and `allocated_slots`.
## Compatibility and limitations
Keys need a total order and equality. The comparison bounds are the AVL height
bound, not wall-clock timings. The spec carries the in-development tag because
its native-lane behaviour is tracked in the linked bug record; the interpreter
lane passes. Hash and linear representations are covered by the adaptive
collection specs, not here.
## Verification guidance and troubleshooting
A failure in an ordering scenario means keys are compared by raw tagged word
instead of value; a failure in a height or comparison scenario means a
rotation or the single-pass update path regressed; a failure in the slot
scenario means removed nodes are no longer reused, so churn grows storage.

## Scenarios

### OrderedMap generic AVL storage

#### orders integer keys whose raw words resemble float tags

- Insert three integer keys out of order into an empty map
- Read the keys back sorted and remove the middle key
   - Expected: map.keys() equals `[3, 10, 18]`
   - Expected: map.get(10) ?? "" equals `ten`
   - Expected: map.remove(10) ?? "" equals `ten`
   - Expected: map.keys() equals `[3, 18]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert three integer keys out of order into an empty map")
var map: OrderedMap<i64, text> = OrderedMap.new()
expect(map.put(18, "eighteen")).to_be(true)
expect(map.put(3, "three")).to_be(true)
expect(map.put(10, "ten")).to_be(true)
step("Read the keys back sorted and remove the middle key")
expect(map.keys()).to_equal([3, 10, 18])
expect(map.get(10) ?? "").to_equal("ten")
expect(map.remove(10) ?? "").to_equal("ten")
expect(map.keys()).to_equal([3, 18])
```

</details>

#### keeps integer keys ordered and values attached through rotations

- Insert 1024 ascending keys so every insert may rotate the tree
- Replace one value and check length, height and endpoints
   - Expected: map.len() equals `1024)  # oracle: 1024 distinct keys were inserted and the replacement added none`
   - Expected: map.get(511) ?? "" equals `replacement`
   - Expected: keys[0] equals `0)  # oracle: smallest inserted key`
   - Expected: keys[1023] equals `1023)  # oracle: largest inserted key, 1024 keys numbered from 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 1024 ascending keys so every insert may rotate the tree")
var map: OrderedMap<i64, text> = OrderedMap.new()
for index in 0..1024:
    expect(map.put(index as i64, "value-{index}")).to_be(true)
step("Replace one value and check length, height and endpoints")
expect(map.put(511, "replacement")).to_be(false)
expect(map.len()).to_equal(1024)  # oracle: 1024 distinct keys were inserted and the replacement added none
expect(map.tree_height()).to_be_less_than(20)
expect(map.get(511) ?? "").to_equal("replacement")
expect(map.get(1024)).to_be_nil()
val keys = map.keys()
expect(keys[0]).to_equal(0)  # oracle: smallest inserted key
expect(keys[1023]).to_equal(1023)  # oracle: largest inserted key, 1024 keys numbered from 0
```

</details>

#### inserts and replaces through one measured AVL search path

- Insert 128 keys and bound the comparisons of each insert by the tree height
- Replace an existing key and check the same comparison bound and the new value
   - Expected: map.len() equals `128)  # oracle: 128 distinct keys were inserted and the replacement added none`
   - Expected: map.get(64) ?? "" equals `replacement`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 128 keys and bound the comparisons of each insert by the tree height")
var map: OrderedMap<i64, text> = OrderedMap.new()
for key in 0..128:
    expect(map.put(key as i64, "value")).to_be(true)
    expect(map.update_comparisons()).to_be_less_than(2 * map.tree_height() + 3)
step("Replace an existing key and check the same comparison bound and the new value")
expect(map.put(64, "replacement")).to_be(false)
expect(map.update_comparisons()).to_be_less_than(2 * map.tree_height() + 3)
expect(map.len()).to_equal(128)  # oracle: 128 distinct keys were inserted and the replacement added none
expect(map.get(64) ?? "").to_equal("replacement")
```

</details>

#### bounds measured lookup comparisons at geometric sizes

- Measure the comparisons of one miss and one hit against the height limits for this size


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
val sizes = [16, 32, 64, 128]
val exclusive_height_limits = [8, 10, 12, 14]
for sample in 0..sizes.len():
    val size = sizes[sample]
    var map: OrderedMap<i64, text> = OrderedMap.new()
    for key in 0..size:
        map.put(key as i64, "value")
    step("Measure the comparisons of one miss and one hit against the height limits for this size")
    val miss_comparisons = map.lookup_comparisons(size as i64)
    val hit_comparisons = map.lookup_comparisons((size - 1) as i64)
    expect(miss_comparisons).to_be_less_than(2 * exclusive_height_limits[sample] + 2)
    expect(hit_comparisons).to_be_less_than(2 * exclusive_height_limits[sample] + 2)
    expect(miss_comparisons).to_be_less_than(2 * map.tree_height() + 3)
    expect(hit_comparisons).to_be_less_than(2 * map.tree_height() + 3)
    expect(map.get(size as i64)).to_be_nil()
    expect(map.contains_key((size - 1) as i64)).to_be(true)
```

</details>

#### preserves generic payloads through two-child removal and slot reuse

- Insert nine text keys and remove the root, which has two children
   - Expected: map.remove("m") ?? -1 equals `1)  # oracle: every key is one byte long, so its payload is 1`
   - Expected: map.get("q") ?? -1 equals `1)  # oracle: every key is one byte long, so its payload is 1`
   - Expected: map.keys() equals `["a", "b", "c", "q", "r", "x", "y", "z"]`
- Remove every remaining key, then insert eight new keys
   - Expected: map.remove(key) ?? -1 equals `1)  # oracle: every key is one byte long, so its payload is 1`
   - Expected: map.len() equals `0)  # oracle: all eight remaining keys were removed`
- Check that the new keys reused the freed slots instead of growing storage
   - Expected: map.allocated_slots() equals `slots`
   - Expected: map.len() equals `8)  # oracle: eight new keys were inserted into the emptied map`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert nine text keys and remove the root, which has two children")
var map: OrderedMap<text, i64> = OrderedMap.new()
for key in ["m", "a", "z", "c", "b", "y", "x", "q", "r"]:
    map.put(key, key.len() as i64)
expect(map.remove("m") ?? -1).to_equal(1)  # oracle: every key is one byte long, so its payload is 1
expect(map.get("q") ?? -1).to_equal(1)  # oracle: every key is one byte long, so its payload is 1
expect(map.keys()).to_equal(["a", "b", "c", "q", "r", "x", "y", "z"])
step("Remove every remaining key, then insert eight new keys")
val slots = map.allocated_slots()
for key in ["a", "b", "c", "q", "r", "x", "y", "z"]:
    expect(map.remove(key) ?? -1).to_equal(1)  # oracle: every key is one byte long, so its payload is 1
expect(map.len()).to_equal(0)  # oracle: all eight remaining keys were removed
for key in ["aa", "bb", "cc", "qq", "rr", "xx", "yy", "zz"]:
    map.put(key, 2)
step("Check that the new keys reused the freed slots instead of growing storage")
expect(map.allocated_slots()).to_equal(slots)
expect(map.len()).to_equal(8)  # oracle: eight new keys were inserted into the emptied map
```

</details>

#### removes a key whose optional payload is nil

- Store a nil optional payload under one key
- Remove the key and check it is absent even though its payload was nil
   - Expected: map.len() equals `0)  # oracle: the only entry was removed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Store a nil optional payload under one key")
var map: OrderedMap<i64, text?> = OrderedMap.new()
expect(map.put(7, nil)).to_be(true)
expect(map.contains_key(7)).to_be(true)
step("Remove the key and check it is absent even though its payload was nil")
map.remove(7)
expect(map.contains_key(7)).to_be(false)
expect(map.len()).to_equal(0)  # oracle: the only entry was removed
```

</details>

#### orders negative and zero integer keys before positive keys

- Insert a negative, a zero and a positive key
   - Expected: map.len() equals `3)  # oracle: three distinct keys were inserted`
- Read the keys back in ascending order
   - Expected: keys.len() equals `3)  # oracle: three distinct keys were inserted`
   - Expected: keys[0] equals `-9)  # oracle: the most negative key sorts first`
   - Expected: keys[1] equals `0)  # oracle: zero sorts between negative and positive keys`
   - Expected: keys[2] equals `7)  # oracle: the positive key sorts last`
- Look up the negative key and remove zero
   - Expected: map.get(-9) ?? -1 equals `90)  # oracle: the payload stored with key -9`
   - Expected: map.remove(0) ?? -1 equals `0)  # oracle: the payload stored with key 0`
   - Expected: map.keys() equals `[-9, 7]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert a negative, a zero and a positive key")
var map: OrderedMap<i64, i64> = OrderedMap.new()
expect(map.put(-9, 90)).to_be(true)
expect(map.put(0, 0)).to_be(true)
expect(map.put(7, 70)).to_be(true)
expect(map.len()).to_equal(3)  # oracle: three distinct keys were inserted
step("Read the keys back in ascending order")
val keys = map.keys()
expect(keys.len()).to_equal(3)  # oracle: three distinct keys were inserted
expect(keys[0]).to_equal(-9)  # oracle: the most negative key sorts first
expect(keys[1]).to_equal(0)  # oracle: zero sorts between negative and positive keys
expect(keys[2]).to_equal(7)  # oracle: the positive key sorts last
expect(map.contains_key(-9)).to_be(true)
step("Look up the negative key and remove zero")
expect(map.get(-9) ?? -1).to_equal(90)  # oracle: the payload stored with key -9
expect(map.remove(0) ?? -1).to_equal(0)  # oracle: the payload stored with key 0
expect(map.keys()).to_equal([-9, 7])
```

</details>

#### orders wide integer keys by value across tagged and boxed forms

- Insert two keys above the inline tagged range and one small key
- Read the keys back by numeric value and look up the first wide key
   - Expected: map.keys() equals `[7, first, second]`
   - Expected: found ?? "" equals `first`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert two keys above the inline tagged range and one small key")
var map: OrderedMap<i64, text> = OrderedMap.new()
val first: i64 = 1152921504606846976
val second: i64 = 1152921504606846977
expect(map.put(second, "second")).to_be(true)
expect(map.put(7, "small")).to_be(true)
expect(map.put(first, "first")).to_be(true)
step("Read the keys back by numeric value and look up the first wide key")
expect(map.keys()).to_equal([7, first, second])
val found = map.get(first)
expect(found ?? "").to_equal("first")
```

</details>

#### keeps text keys whose byte comparison differs by two

- Insert two text keys whose first bytes differ by two
- Read the keys back in byte order
   - Expected: map.keys() equals `["a", "c"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Insert two text keys whose first bytes differ by two")
var map: OrderedMap<text, i64> = OrderedMap.new()
expect(map.put("c", 3)).to_be(true)
expect(map.put("a", 1)).to_be(true)
step("Read the keys back in byte order")
expect(map.keys()).to_equal(["a", "c"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-002`
- `REQ-PSC-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `74651aae3e413d6f09447f201036c46282ef0a687b42f9f8cb2db88ff6ba436e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `74651aae3e413d6f09447f201036c46282ef0a687b42f9f8cb2db88ff6ba436e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `74651aae3e413d6f09447f201036c46282ef0a687b42f9f8cb2db88ff6ba436e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/ordered_map_spec.spl
mirror: src/collections/ordered_map_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/ordered_map_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/ordered_map_spec.spl:39:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'orders integer keys whose raw words resemble float tags' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/ordered_map_spec.spl:52:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps integer keys ordered and values attached through rotations' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/ordered_map_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'inserts and replaces through one measured AVL search path' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
