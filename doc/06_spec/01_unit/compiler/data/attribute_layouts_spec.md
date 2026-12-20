# attribute_layouts_spec

> Combination matrix for node attribute backing layouts (`AttributeStoreV1`) and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# attribute_layouts_spec

Combination matrix for node attribute backing layouts (`AttributeStoreV1`) and

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/attribute_layouts_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Combination matrix for node attribute backing layouts (`AttributeStoreV1`) and
side-array data layouts (`AttrGroupStoreV1`, AoS / SoA). Layouts: embedded,
column (implicit node-id index), array_index (node holds a slot index into a
compact side array), sparse_hash, and the two pointer layouts array_ptr and
hash_ptr. Readers are compiler authors choosing a node attribute placement.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/attribute_layouts_spec.spl
## Compatibility and limitations
Default OFF: `direct` stays the built-in default. array_ptr and hash_ptr fail
fast at construction: safe Simple has no stable element reference that
survives side-array growth or hash rehash (see the node attribute spec doc).
## Verification guidance and troubleshooting
Every layout must answer the same value, presence, absence and length for the
same operation sequence, including across growth and rehash.

## Scenarios

### node attribute backing layouts

#### resolves every layout token and round-trips it

- Each token parses to a placement whose token reads back the same
   - Expected: p.is_ok() is true
   - Expected: attr_placement_token_v1(p.unwrap()) equals `token`
   - Expected: attr_placement_from_token_v1("bogus").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-01
step("Each token parses to a placement whose token reads back the same")
for token in ["direct", "column", "array_index", "sparse_hash", "array_ptr", "hash_ptr"]:
    val p = attr_placement_from_token_v1(token)
    expect(p.is_ok()).to_equal(true)
    expect(attr_placement_token_v1(p.unwrap())).to_equal(token)
expect(attr_placement_from_token_v1("bogus").is_err()).to_equal(true)
```

</details>

#### reads back what it writes on every supported layout

- Write, overwrite, read, retire and re-retire node ids on each supported layout and compare the answers
   - Expected: s.placement_token() equals `token`
   - Expected: s.has(3) is false
   - Expected: s.set(3, 42).is_ok() is true
   - Expected: s.set(0, 0).is_ok() is true
   - Expected: s.get(3).unwrap() equals `42)  # oracle: the value written to node 3 one statement earlier`
   - Expected: s.get(0).unwrap() equals `0)  # oracle: zero was written to node 0 and must stay present, distinct from... (full value in folded executable source)`
   - Expected: s.has(1) is false
   - Expected: s.set(3, 43).is_ok() is true
   - Expected: s.get(3).unwrap() equals `43)  # oracle: overwriting node 3 replaces the earlier value 42`
   - Expected: s.len() equals `2)  # oracle: nodes 3 and 0 are live; the overwrite did not add an entry`
   - Expected: s.retire(3) is true
   - Expected: s.retire(3) is false
   - Expected: s.get(3).is_err() is true
   - Expected: s.len() equals `1)  # oracle: only node 0 remains after node 3 was retired`
   - Expected: s.set(-1, 1).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Write, overwrite, read, retire and re-retire node ids on each supported layout and compare the answers")
# @req NODEATTR-LAYOUT-02
for token in SUPPORTED:
    var s = store_for(token)
    expect(s.placement_token()).to_equal(token)
    expect(s.has(3)).to_equal(false)
    expect(s.set(3, 42).is_ok()).to_equal(true)
    expect(s.set(0, 0).is_ok()).to_equal(true)
    expect(s.get(3).unwrap()).to_equal(42)  # oracle: the value written to node 3 one statement earlier
    expect(s.get(0).unwrap()).to_equal(0)  # oracle: zero was written to node 0 and must stay present, distinct from absent
    expect(s.has(1)).to_equal(false)
    expect(s.set(3, 43).is_ok()).to_equal(true)
    expect(s.get(3).unwrap()).to_equal(43)  # oracle: overwriting node 3 replaces the earlier value 42
    expect(s.len()).to_equal(2)  # oracle: nodes 3 and 0 are live; the overwrite did not add an entry
    expect(s.retire(3)).to_equal(true)
    expect(s.retire(3)).to_equal(false)
    expect(s.get(3).is_err()).to_equal(true)
    expect(s.len()).to_equal(1)  # oracle: only node 0 remains after node 3 was retired
    expect(s.set(-1, 1).is_err()).to_equal(true)
```

</details>

#### round-trips wide, small, negative, 3, zero, and nil across all four layouts on AttributeStoreV1<i64>

- Values 9000000000, 7, -5, 3, 0 and absent/retired must match identically across Embedded, Column, ArrayIndex, and SparseHash
   - Expected: s.has(3) is false
   - Expected: s.set(1, 9000000000).is_ok() is true
   - Expected: s.set(2, 7).is_ok() is true
   - Expected: s.set(3, -5).is_ok() is true
   - Expected: s.set(4, 3).is_ok() is true
   - Expected: s.set(5, 0).is_ok() is true
   - Expected: s.get(1).unwrap() equals `9000000000)  # oracle: 9000000000 exceeds the 32-bit range, so it pins wide-v... (full value in folded executable source)`
   - Expected: s.get(2).unwrap() equals `7)  # oracle: the value written to node 2`
   - Expected: s.get(3).unwrap() equals `-5)  # oracle: a negative value written to node 3`
   - Expected: s.get(4).unwrap() equals `3)  # oracle: the value written to node 4`
   - Expected: s.get(5).unwrap() equals `0)  # oracle: zero written to node 5 stays present`
   - Expected: s.get(6).is_err() is true
   - Expected: s.has(4) is true
   - Expected: s.len() equals `5)  # oracle: nodes 1 to 5 were set`
   - Expected: s.retire(4) is true
   - Expected: s.has(4) is false
   - Expected: s.get(4).is_err() is true
   - Expected: s.len() equals `4)  # oracle: node 4 was retired from five live nodes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-02
step("Values 9000000000, 7, -5, 3, 0 and absent/retired must match identically across Embedded, Column, ArrayIndex, and SparseHash")
for token in SUPPORTED:
    var s = store_for(token)
    expect(s.has(3)).to_equal(false)
    expect(s.set(1, 9000000000).is_ok()).to_equal(true)
    expect(s.set(2, 7).is_ok()).to_equal(true)
    expect(s.set(3, -5).is_ok()).to_equal(true)
    expect(s.set(4, 3).is_ok()).to_equal(true)
    expect(s.set(5, 0).is_ok()).to_equal(true)
    expect(s.get(1).unwrap()).to_equal(9000000000)  # oracle: 9000000000 exceeds the 32-bit range, so it pins wide-value storage
    expect(s.get(2).unwrap()).to_equal(7)  # oracle: the value written to node 2
    expect(s.get(3).unwrap()).to_equal(-5)  # oracle: a negative value written to node 3
    expect(s.get(4).unwrap()).to_equal(3)  # oracle: the value written to node 4
    expect(s.get(5).unwrap()).to_equal(0)  # oracle: zero written to node 5 stays present
    expect(s.get(6).is_err()).to_equal(true)
    expect(s.has(4)).to_equal(true)
    expect(s.len()).to_equal(5)  # oracle: nodes 1 to 5 were set
    expect(s.retire(4)).to_equal(true)
    expect(s.has(4)).to_equal(false)
    expect(s.get(4).is_err()).to_equal(true)
    expect(s.len()).to_equal(4)  # oracle: node 4 was retired from five live nodes
```

</details>

#### keeps every value across growth and rehash on every supported layout

- Insert 600 sparse ids, retire every third, re-insert; all layouts agree
   - Expected: s.len() equals `400)  # oracle: of 600 inserted ids, the 200 with i % 3 == 0 were retired`
   - Expected: s.has(i * 7) is false
   - Expected: s.get(i * 7).unwrap() equals `i * 3 + 1`
   - Expected: s.len() equals `600)  # oracle: the 200 retired ids were set again, restoring all 600`
   - Expected: s.get(21).unwrap() equals `-3)  # oracle: node 21 is i = 3 and was re-set to -i`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-03
step("Insert 600 sparse ids, retire every third, re-insert; all layouts agree")
for token in SUPPORTED:
    var s = store_for(token)
    var i = 0
    while i < 600:
        s.set(i * 7, i * 3 + 1)
        i = i + 1
    i = 0
    while i < 600:
        if i % 3 == 0:
            s.retire(i * 7)
        i = i + 1
    expect(s.len()).to_equal(400)  # oracle: of 600 inserted ids, the 200 with i % 3 == 0 were retired
    i = 0
    while i < 600:
        if i % 3 == 0:
            expect(s.has(i * 7)).to_equal(false)
        else:
            expect(s.get(i * 7).unwrap()).to_equal(i * 3 + 1)
        i = i + 1
    i = 0
    while i < 600:
        if i % 3 == 0:
            s.set(i * 7, -i)
        i = i + 1
    expect(s.len()).to_equal(600)  # oracle: the 200 retired ids were set again, restoring all 600
    expect(s.get(21).unwrap()).to_equal(-3)  # oracle: node 21 is i = 3 and was re-set to -i
```

</details>

#### reuses retired side-array slots on array_index instead of growing

- Fill two side-array slots, retire one node, then store a third node and count the slots
   - Expected: s.side_slots() equals `2)  # oracle: two nodes (10 and 20) occupy two slots`
   - Expected: s.side_slots() equals `2)  # oracle: node 30 reused the slot freed by node 10, so the count did not ... (full value in folded executable source)`
   - Expected: s.get(30).unwrap() equals `3)  # oracle: the value stored for node 30`
   - Expected: s.get(20).unwrap() equals `2)  # oracle: the value stored for node 20`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Fill two side-array slots, retire one node, then store a third node and count the slots")
# @req NODEATTR-LAYOUT-03
var s = attr_store_indexed_v1<i64>("a", CellsV1.create())
s.set(10, 1)
s.set(20, 2)
expect(s.side_slots()).to_equal(2)  # oracle: two nodes (10 and 20) occupy two slots
s.retire(10)
s.set(30, 3)
expect(s.side_slots()).to_equal(2)  # oracle: node 30 reused the slot freed by node 10, so the count did not grow
expect(s.get(30).unwrap()).to_equal(3)  # oracle: the value stored for node 30
expect(s.get(20).unwrap()).to_equal(2)  # oracle: the value stored for node 20
```

</details>

#### stores the slot index on the node for array_index

- Store a value for node 5 on an array_index store, read the node's slot index, then retire it
   - Expected: node_index.owner_read(5) equals `Some(0)`
   - Expected: node_index.owner_read(5) equals `None`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Store a value for node 5 on an array_index store, read the node's slot index, then retire it")
val node_index = CellsV1.create()
var s = attr_store_indexed_v1<i64>("a", node_index)
s.set(5, 99)
expect(node_index.owner_read(5)).to_equal(Some(0))
s.retire(5)
expect(node_index.owner_read(5)).to_equal(None)
```

</details>

#### fails fast for the pointer layouts

- array_ptr and hash_ptr have no safe stable reference across growth or rehash
   - Expected: r.is_err() is true
   - Expected: attr_store_for_token_v1("a", token, CellsV1.create()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-04
step("array_ptr and hash_ptr have no safe stable reference across growth or rehash")
for token in ["array_ptr", "hash_ptr"]:
    val r = attr_store_detached_v1<i64>("a", attr_placement_from_token_v1(token).unwrap())
    expect(r.is_err()).to_equal(true)
    expect(attr_store_for_token_v1("a", token, CellsV1.create()).is_err()).to_equal(true)
```

</details>

### AoS and SoA side-array data layouts

#### resolves the layout tokens with SoA as the default

- Resolve the aos, soa, empty and unknown layout tokens
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("aos").unwrap()) equals `aos`
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("soa").unwrap()) equals `soa`
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("").unwrap()) equals `soa`
   - Expected: attr_layout_from_token_v1("rows").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the aos, soa, empty and unknown layout tokens")
# @req NODEATTR-LAYOUT-05
expect(attr_layout_token_v1(attr_layout_from_token_v1("aos").unwrap())).to_equal("aos")
expect(attr_layout_token_v1(attr_layout_from_token_v1("soa").unwrap())).to_equal("soa")
expect(attr_layout_token_v1(attr_layout_from_token_v1("").unwrap())).to_equal("soa")
expect(attr_layout_from_token_v1("rows").is_err()).to_equal(true)
```

</details>

#### answers identically for every applicable layout x AoS/SoA

- column and array_index side arrays take AoS or SoA; embedded and hash do not
   - Expected: g.layout_token() equals `layout`
   - Expected: g.has(4) is false
   - Expected: g.set(i * 5, i % 3, i).is_ok() is true
   - Expected: g.get(10, 2).unwrap() equals `2)  # oracle: node 10 is i = 2, so it sits in column 2 with value i`
   - Expected: g.get(10, 0).is_err() is true
   - Expected: g.set(10, 3, 1).is_err() is true
   - Expected: g.rows() equals `300)  # oracle: 300 distinct node ids were written`
   - Expected: g.retire(10) is true
   - Expected: g.has(10) is false
   - Expected: g.rows() equals `299)  # oracle: one row was retired from 300`
   - Expected: g.get(1495, 2).unwrap() equals `299)  # oracle: node 1495 is i = 299, column 299 % 3 = 2, value i`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-05
step("column and array_index side arrays take AoS or SoA; embedded and hash do not")
for placement in ["column", "array_index"]:
    for layout in ["aos", "soa"]:
        var g = attr_group_store_v1<i64>("g", attr_placement_from_token_v1(placement).unwrap(), 3,
                                         attr_layout_from_token_v1(layout).unwrap()).unwrap()
        expect(g.layout_token()).to_equal(layout)
        expect(g.has(4)).to_equal(false)
        var i = 0
        while i < 300:
            expect(g.set(i * 5, i % 3, i).is_ok()).to_equal(true)
            i = i + 1
        expect(g.get(10, 2).unwrap()).to_equal(2)  # oracle: node 10 is i = 2, so it sits in column 2 with value i
        expect(g.get(10, 0).is_err()).to_equal(true)
        expect(g.set(10, 3, 1).is_err()).to_equal(true)
        expect(g.rows()).to_equal(300)  # oracle: 300 distinct node ids were written
        expect(g.retire(10)).to_equal(true)
        expect(g.has(10)).to_equal(false)
        expect(g.rows()).to_equal(299)  # oracle: one row was retired from 300
        expect(g.get(1495, 2).unwrap()).to_equal(299)  # oracle: node 1495 is i = 299, column 299 % 3 = 2, value i
```

</details>

#### rejects AoS/SoA on layouts without a side array

- Ask for an AoS group store on every placement that has no side array
   - Expected: r.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask for an AoS group store on every placement that has no side array")
for placement in ["direct", "sparse_hash", "array_ptr", "hash_ptr"]:
    val r = attr_group_store_v1<i64>("g", attr_placement_from_token_v1(placement).unwrap(), 2, AttrLayoutV1.Aos)
    expect(r.is_err()).to_equal(true)
```

</details>

### concrete i64 node attribute store (AttrI64StoreV1)

#### round-trips wide, small, zero and negative values on every detached layout

- Same sequence that the node-attr self-check runs, plus the x8 / div8 shapes
   - Expected: s.placement_token() equals `token`
   - Expected: s.has(3) is false
   - Expected: s.set(3, 9000000000) is true
   - Expected: s.set(5, 7) is true
   - Expected: s.set(8, -5) is true
   - Expected: s.set(0, 0) is true
   - Expected: s.get(3).unwrap() equals `9000000000)  # oracle: 9000000000 exceeds the 32-bit range, so it pins wide-v... (full value in folded executable source)`
   - Expected: s.get(5).unwrap() equals `7)  # oracle: the value written to node 5`
   - Expected: s.get(8).unwrap() equals `-5)  # oracle: a negative value written to node 8`
   - Expected: s.get(0).unwrap() equals `0)  # oracle: zero written to node 0 stays present`
   - Expected: s.len() equals `4)  # oracle: nodes 3, 5, 8 and 0 were set`
   - Expected: s.set(5, 8) is true
   - Expected: s.get(5).unwrap() equals `8)  # oracle: the overwrite of node 5 replaces 7`
   - Expected: s.len() equals `4)  # oracle: the overwrite did not add an entry`
   - Expected: s.retire(5) is true
   - Expected: s.retire(5) is false
   - Expected: s.get(5).is_err() is true
   - Expected: s.has(5) is false
   - Expected: s.len() equals `3)  # oracle: node 5 was retired from four live nodes`
   - Expected: s.set(9, 11) is true
   - Expected: s.get(9).unwrap() equals `11)  # oracle: the value written to node 9 after the retirement`
   - Expected: s.set(-1, 1) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
# @req NODEATTR-LAYOUT-02
step("Same sequence that the node-attr self-check runs, plus the x8 / div8 shapes")
for token in ["column", "array_index", "sparse_hash"]:
    var s = attr_i64_store_v1("a", attr_placement_from_token_v1(token).unwrap()).unwrap()
    expect(s.placement_token()).to_equal(token)
    expect(s.has(3)).to_equal(false)
    expect(s.set(3, 9000000000)).to_equal(true)
    expect(s.set(5, 7)).to_equal(true)
    expect(s.set(8, -5)).to_equal(true)
    expect(s.set(0, 0)).to_equal(true)
    expect(s.get(3).unwrap()).to_equal(9000000000)  # oracle: 9000000000 exceeds the 32-bit range, so it pins wide-value storage
    expect(s.get(5).unwrap()).to_equal(7)  # oracle: the value written to node 5
    expect(s.get(8).unwrap()).to_equal(-5)  # oracle: a negative value written to node 8
    expect(s.get(0).unwrap()).to_equal(0)  # oracle: zero written to node 0 stays present
    expect(s.len()).to_equal(4)  # oracle: nodes 3, 5, 8 and 0 were set
    expect(s.set(5, 8)).to_equal(true)
    expect(s.get(5).unwrap()).to_equal(8)  # oracle: the overwrite of node 5 replaces 7
    expect(s.len()).to_equal(4)  # oracle: the overwrite did not add an entry
    expect(s.retire(5)).to_equal(true)
    expect(s.retire(5)).to_equal(false)
    expect(s.get(5).is_err()).to_equal(true)
    expect(s.has(5)).to_equal(false)
    expect(s.len()).to_equal(3)  # oracle: node 5 was retired from four live nodes
    expect(s.set(9, 11)).to_equal(true)
    expect(s.get(9).unwrap()).to_equal(11)  # oracle: the value written to node 9 after the retirement
    expect(s.set(-1, 1)).to_equal(false)
```

</details>

#### refuses direct and pointer layouts

- Ask for an i64 store on the direct and pointer placements
   - Expected: attr_i64_store_v1("a", attr_placement_from_token_v1(token).unwrap()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask for an i64 store on the direct and pointer placements")
for token in ["direct", "array_ptr", "hash_ptr"]:
    expect(attr_i64_store_v1("a", attr_placement_from_token_v1(token).unwrap()).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `74cd11d1847fa1cb72690fc8d3fb93005e16de98949d7d76634c071a01b09db6`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `74cd11d1847fa1cb72690fc8d3fb93005e16de98949d7d76634c071a01b09db6`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `74cd11d1847fa1cb72690fc8d3fb93005e16de98949d7d76634c071a01b09db6`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/attribute_layouts_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/attribute_layouts_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/attribute_layouts_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'resolves every layout token and round-trips it' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/attribute_layouts_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reads back what it writes on every supported layout' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/attribute_layouts_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'round-trips wide, small, negative, 3, zero, and nil across all four layouts on AttributeStoreV1<i64>' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/attribute_layouts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
