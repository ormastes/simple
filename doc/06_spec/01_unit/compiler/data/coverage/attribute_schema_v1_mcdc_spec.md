# attribute_schema_v1_mcdc_spec

> AttributeStoreV1, AttrI64StoreV1 and AttrGroupStoreV1 keep one node attribute on the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# attribute_schema_v1_mcdc_spec

AttributeStoreV1, AttrI64StoreV1 and AttrGroupStoreV1 keep one node attribute on the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
AttributeStoreV1, AttrI64StoreV1 and AttrGroupStoreV1 keep one node attribute on the
main node, in an id-indexed array, in an array reached through a per-node index, or in
a hash, and they must answer the same presence, value and retirement questions on every
placement. This spec pins the refusals and the edge cases the placement parity specs
do not reach. Readers are compiler authors who apply a node attribute to a pool.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl
## Compatibility and limitations
Pointer placements are rejected at construction, so the pointer arms inside the store
methods cannot be reached through the public API.
## Verification guidance and troubleshooting
A RED scenario names the placement it ran on; compare the same operation on the other
placements before changing a store.

## Scenarios

### Attribute tokens

#### maps every placement token both ways and refuses an unknown one

- Parse each placement token and print each placement back
- Verify the round trip and the refusal
   - Expected: attr_placement_token_v1(attr_placement_from_token_v1(pair.0).unwrap()) equals `pair.1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-01
step("Parse each placement token and print each placement back")
val tokens = [("direct", "direct"), ("embed", "direct"), ("embedded", "direct"), ("column", "column"),
    ("sparse_hash", "sparse_hash"), ("array_index", "array_index"), ("array_ptr", "array_ptr"), ("hash_ptr", "hash_ptr")]
step("Verify the round trip and the refusal")
for pair in tokens:
    expect(attr_placement_token_v1(attr_placement_from_token_v1(pair.0).unwrap())).to_equal(pair.1)
expect(attr_placement_from_token_v1("btree").unwrap_err()).to_contain("unknown attribute storage token")
```

</details>

#### maps layout tokens with soa as the default

- Parse soa, the empty token, aos and an unknown one
- Verify the layouts and the refusal
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("soa").unwrap()) equals `soa`
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("").unwrap()) equals `"soa")  # oracle: an absent token means the default layout`
   - Expected: attr_layout_token_v1(attr_layout_from_token_v1("aos").unwrap()) equals `aos`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-01
step("Parse soa, the empty token, aos and an unknown one")
step("Verify the layouts and the refusal")
expect(attr_layout_token_v1(attr_layout_from_token_v1("soa").unwrap())).to_equal("soa")
expect(attr_layout_token_v1(attr_layout_from_token_v1("").unwrap())).to_equal("soa")  # oracle: an absent token means the default layout
expect(attr_layout_token_v1(attr_layout_from_token_v1("aos").unwrap())).to_equal("aos")
expect(attr_layout_from_token_v1("tiled").unwrap_err()).to_contain("unknown attribute data layout")
```

</details>

### Attribute store edge cases

#### refuses a negative node id on every placement

- Set a negative node on embedded, column, array_index and sparse_hash stores
- Verify each refusal names the node


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-02
step("Set a negative node on embedded, column, array_index and sparse_hash stores")
step("Verify each refusal names the node")
for token in ["direct", "column", "array_index", "sparse_hash"]:
    var store = store_for(token)
    expect(store.set(-1, 5).unwrap_err()).to_contain("negative node id")
    expect(store.has(-1)).to_be(false)
```

</details>

#### answers absent for a node that was never written, on every placement

- Read a node beyond what any placement has stored
- Verify the absent error and a false presence
   - Expected: store.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-02
step("Read a node beyond what any placement has stored")
step("Verify the absent error and a false presence")
for token in ["direct", "column", "array_index", "sparse_hash"]:
    val store = store_for(token)
    expect(store.has(9)).to_be(false)
    expect(store.get(9).unwrap_err()).to_contain("absent")
    expect(store.len()).to_equal(0)
```

</details>

#### retires present nodes and ignores absent ones, on every placement

- Set two nodes, retire one, retire it again, retire an unknown node
- Verify counts and that the other node survives
   - Expected: store.len() equals `1`
   - Expected: store.get(5).unwrap() equals `50`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-02
step("Set two nodes, retire one, retire it again, retire an unknown node")
step("Verify counts and that the other node survives")
for token in ["direct", "column", "array_index", "sparse_hash"]:
    var store = store_for(token)
    store.set(2, 20)
    store.set(5, 50)
    expect(store.retire(2)).to_be(true)
    expect(store.retire(2)).to_be(false)  # oracle: already retired
    expect(store.retire(77)).to_be(false)
    expect(store.len()).to_equal(1)
    expect(store.has(5)).to_be(true)
    expect(store.get(5).unwrap()).to_equal(50)
```

</details>

#### overwrites in place without growing the count

- Set the same node twice on every placement
- Verify the latest value and a count of one
   - Expected: store.get(3).unwrap() equals `2`
   - Expected: store.len() equals `1)  # oracle: an overwrite is not a new entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-02
step("Set the same node twice on every placement")
step("Verify the latest value and a count of one")
for token in ["direct", "column", "array_index", "sparse_hash"]:
    var store = store_for(token)
    store.set(3, 1)
    store.set(3, 2)
    expect(store.get(3).unwrap()).to_equal(2)
    expect(store.len()).to_equal(1)  # oracle: an overwrite is not a new entry
```

</details>

#### reuses the side slot of a retired node on array_index

- Set, retire, then set another node
- Verify no extra slot was added and the slot lookup is consistent
   - Expected: first_slots equals `1`
   - Expected: store.side_slots() equals `1)  # oracle: the freed slot is reused`
   - Expected: store.get(8).unwrap() equals `80`
   - Expected: store.placement_token() equals `array_index`
   - Expected: store.slot_of(8) equals `0`
   - Expected: store.slot_of(99) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-02
step("Set, retire, then set another node")
var store = store_for("array_index")
store.set(1, 10)
val first_slots = store.side_slots()
store.retire(1)
store.set(8, 80)
step("Verify no extra slot was added and the slot lookup is consistent")
expect(first_slots).to_equal(1)
expect(store.side_slots()).to_equal(1)  # oracle: the freed slot is reused
expect(store.get(8).unwrap()).to_equal(80)
expect(store.placement_token()).to_equal("array_index")
expect(store.slot_of(8)).to_equal(0)
expect(store.slot_of(99)).to_equal(-1)
```

</details>

### Detached and indexed stores

#### builds each supported detached placement and refuses the rest

- Build a detached store for every placement
- Verify which succeed and the refusal messages


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-03
step("Build a detached store for every placement")
val column = attr_store_detached_v1("a", AttrPlacementV1.Column)
val hash = attr_store_detached_v1("a", AttrPlacementV1.SparseHash)
val index = attr_store_detached_v1("a", AttrPlacementV1.ArrayIndex)
val embedded = attr_store_detached_v1("a", AttrPlacementV1.Embedded)
val array_ptr = attr_store_detached_v1("a", AttrPlacementV1.ArrayPointer)
val hash_ptr = attr_store_detached_v1("a", AttrPlacementV1.HashPointer)
step("Verify which succeed and the refusal messages")
expect(column.is_ok()).to_be(true)
expect(hash.is_ok()).to_be(true)
expect(index.is_ok()).to_be(true)
expect(embedded.unwrap_err()).to_contain("needs an owner")
expect(array_ptr.unwrap_err()).to_contain("unsupported")
expect(hash_ptr.unwrap_err()).to_contain("unsupported")
```

</details>

#### refuses pointer tokens at construction and builds an indexed store over a caller index

- Build from pointer tokens and from an explicit index owner
- Verify the refusals and that the indexed store works
   - Expected: indexed.get(4).unwrap() equals `40`
   - Expected: indexed.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-03
step("Build from pointer tokens and from an explicit index owner")
val array_ptr = attr_store_for_token_v1("op", "array_ptr", Cells.create())
val hash_ptr = attr_store_for_token_v1("op", "hash_ptr", Cells.create())
var indexed: AttributeStoreV1<i64> = attr_store_indexed_v1("op", Cells.create())
indexed.set(4, 40)
step("Verify the refusals and that the indexed store works")
expect(array_ptr.unwrap_err()).to_contain("unsupported")
expect(hash_ptr.unwrap_err()).to_contain("unsupported")
expect(indexed.get(4).unwrap()).to_equal(40)
expect(indexed.len()).to_equal(1)
```

</details>

### Scalar i64 store

#### stores, overwrites, reuses slots and retires on every supported placement

- Run the same sequence on column, sparse_hash and array_index
   - Expected: store.get(4).unwrap() equals `41`
   - Expected: store.len() equals `2`
   - Expected: store.get(6).unwrap() equals `60`
- Verify the refusals for placements without a scalar array


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-03
step("Run the same sequence on column, sparse_hash and array_index")
for placement in [AttrPlacementV1.Column, AttrPlacementV1.SparseHash, AttrPlacementV1.ArrayIndex]:
    var store = attr_i64_store_v1("n", placement).unwrap()
    expect(store.set(-1, 1)).to_be(false)
    expect(store.has(4)).to_be(false)
    expect(store.get(4).is_err()).to_be(true)
    expect(store.set(4, 40)).to_be(true)
    expect(store.set(4, 41)).to_be(true)
    expect(store.set(1, 10)).to_be(true)
    expect(store.get(4).unwrap()).to_equal(41)
    expect(store.len()).to_equal(2)
    expect(store.retire(1)).to_be(true)
    expect(store.retire(1)).to_be(false)
    expect(store.set(6, 60)).to_be(true)
    expect(store.get(6).unwrap()).to_equal(60)
    expect(store.placement_token().len()).to_be_greater_than(0)
step("Verify the refusals for placements without a scalar array")
expect(attr_i64_store_v1("n", AttrPlacementV1.Embedded).unwrap_err()).to_contain("needs an owner")
expect(attr_i64_store_v1("n", AttrPlacementV1.ArrayPointer).unwrap_err()).to_contain("unsupported")
expect(attr_i64_store_v1("n", AttrPlacementV1.HashPointer).unwrap_err()).to_contain("unsupported")
```

</details>

### Grouped attribute store

#### refuses a group with no side array or no fields

- Build groups on embedded and hash placements and with zero fields
- Verify each refusal


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-04
step("Build groups on embedded and hash placements and with zero fields")
val embedded = attr_group_store_v1("g", AttrPlacementV1.Embedded, 2, AttrLayoutV1.Soa)
val hash = attr_group_store_v1("g", AttrPlacementV1.SparseHash, 2, AttrLayoutV1.Aos)
val empty = attr_group_store_v1("g", AttrPlacementV1.Column, 0, AttrLayoutV1.Soa)
step("Verify each refusal")
expect(embedded.unwrap_err()).to_contain("no side array")
expect(hash.unwrap_err()).to_contain("no side array")
expect(empty.unwrap_err()).to_contain("at least one field")
```

</details>

#### validates node and field ranges on set and get

- Set and get with a negative node, a negative field and a field past the end
- Verify each refusal


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-04
step("Set and get with a negative node, a negative field and a field past the end")
var group: AttrGroupStoreV1<i64> = attr_group_store_v1("g", AttrPlacementV1.Column, 2, AttrLayoutV1.Soa).unwrap()
step("Verify each refusal")
expect(group.set(-1, 0, 1).unwrap_err()).to_contain("negative node id")
expect(group.set(0, -1, 1).unwrap_err()).to_contain("out of range")
expect(group.set(0, 2, 1).unwrap_err()).to_contain("out of range")
expect(group.get(0, -1).unwrap_err()).to_contain("out of range")
expect(group.get(0, 2).unwrap_err()).to_contain("out of range")
expect(group.get(0, 0).unwrap_err()).to_contain("absent")
```

</details>

#### keeps rows apart, reuses retired rows and ignores retiring an absent node

- Run the same sequence for each placement and layout pairing
   - Expected: group.rows() equals `2`
   - Expected: group.get(3, 1).unwrap() equals `31`
   - Expected: group.rows() equals `2`
   - Expected: group.layout_token().len() equals `3`
- Verify the loop ran every pairing without failure
   - Expected: attr_layout_token_v1(AttrLayoutV1.Aos) equals `aos`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-04
step("Run the same sequence for each placement and layout pairing")
for placement in [AttrPlacementV1.Column, AttrPlacementV1.ArrayIndex]:
    for layout in [AttrLayoutV1.Aos, AttrLayoutV1.Soa]:
        var group: AttrGroupStoreV1<i64> = attr_group_store_v1("g", placement, 2, layout).unwrap()
        expect(group.set(3, 0, 30).is_ok()).to_be(true)
        expect(group.set(3, 1, 31).is_ok()).to_be(true)
        expect(group.set(5, 0, 50).is_ok()).to_be(true)
        expect(group.has(3)).to_be(true)
        expect(group.has(4)).to_be(false)
        expect(group.rows()).to_equal(2)
        expect(group.get(3, 1).unwrap()).to_equal(31)
        expect(group.get(5, 1).unwrap_err()).to_contain("absent")  # oracle: field 1 of node 5 was never written
        expect(group.retire(3)).to_be(true)
        expect(group.retire(3)).to_be(false)
        expect(group.retire(40)).to_be(false)
        expect(group.set(7, 0, 70).is_ok()).to_be(true)
        expect(group.rows()).to_equal(2)
        expect(group.layout_token().len()).to_equal(3)
step("Verify the loop ran every pairing without failure")
expect(attr_layout_token_v1(AttrLayoutV1.Aos)).to_equal("aos")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 13 |
| Active scenarios | 13 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4eac94bdb88a8cd9cbba06c9b0a3683cac23c25585e5c53329582be7d945feb7`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4eac94bdb88a8cd9cbba06c9b0a3683cac23c25585e5c53329582be7d945feb7`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4eac94bdb88a8cd9cbba06c9b0a3683cac23c25585e5c53329582be7d945feb7`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 17 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/data/coverage/attribute_schema_v1_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, traceability, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
