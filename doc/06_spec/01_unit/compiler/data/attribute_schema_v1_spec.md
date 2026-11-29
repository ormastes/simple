# attribute_schema_v1_spec

> One typed read/write/presence/retire API (`AttributeStoreV1`) over the three node

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# attribute_schema_v1_spec

One typed read/write/presence/retire API (`AttributeStoreV1`) over the three node

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/attribute_schema_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
One typed read/write/presence/retire API (`AttributeStoreV1`) over the three node
attribute placements: embedded on the main node (owner delegate), dense column
indexed by node id, and sparse hash. The placement is chosen once at construction
from a storage token resolved by the W1 rule resolver; an access never compares a
token string. Readers are compiler authors applying attributes to AST nodes.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/attribute_schema_v1_spec.spl
## Compatibility and limitations
Default OFF: nothing in the compiler constructs an AttributeStoreV1 yet; owner
arrays are unchanged. Interpreter lane only.
## Verification guidance and troubleshooting
A RED on one backend only is a parity defect: all three must answer the same
value, presence and absence for the same operation sequence.

## Scenarios

### AttributeStoreV1 over three placements

#### answers identical values, presence and retirement on the embedded placement

- Run the shared set, overwrite, retire and absence sequence against a store built from the direct token


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Run the shared set, overwrite, retire and absence sequence against a store built from the direct token")
exercise("direct")
```

</details>

#### answers identical values, presence and retirement on the column placement

- Run the same sequence against a store built from the column token


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the same sequence against a store built from the column token")
exercise("column")
```

</details>

#### answers identical values, presence and retirement on the sparse hash placement

- Run the same sequence against a store built from the sparse_hash token


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the same sequence against a store built from the sparse_hash token")
exercise("sparse_hash")
```

</details>

#### keeps a zero value present and distinct from absent on every placement

- Store zero on each placement and read presence and value back
   - Expected: store.set(2, 0).is_ok() is true
   - Expected: store.has(2) is true
   - Expected: store.get(2).unwrap() equals `0)  # oracle: the zero written to node 2 on the line above must read back as ... (full value in folded executable source)`
   - Expected: store.has(1) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Store zero on each placement and read presence and value back")
for token in ["direct", "column", "sparse_hash"]:
    val owner = OwnerCellsV1.create()
    var store = make_store(token, owner)
    expect(store.set(2, 0).is_ok()).to_equal(true)
    expect(store.has(2)).to_equal(true)
    expect(store.get(2).unwrap()).to_equal(0)  # oracle: the zero written to node 2 on the line above must read back as a present value
    expect(store.has(1)).to_equal(false)
```

</details>

#### writes through to the owner only on the embedded placement

- Write node 1 through an embedded store and a column store that share no owner cells, then read the owner back
   - Expected: owner.owner_read(1) equals `Some(9)`
   - Expected: owner2.owner_read(1) equals `None`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write node 1 through an embedded store and a column store that share no owner cells, then read the owner back")
val owner = OwnerCellsV1.create()
var emb = make_store("direct", owner)
emb.set(1, 9)
expect(owner.owner_read(1)).to_equal(Some(9))
val owner2 = OwnerCellsV1.create()
var col = make_store("column", owner2)
col.set(1, 9)
expect(owner2.owner_read(1)).to_equal(None)
```

</details>

#### rejects an unknown storage token once at construction

- Build a store from the unknown token bogus
   - Expected: attr_store_for_token_v1("op", "bogus", owner).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a store from the unknown token bogus")
val owner = OwnerCellsV1.create()
expect(attr_store_for_token_v1("op", "bogus", owner).is_err()).to_equal(true)
```

</details>

#### switches placement by SDN rule, resolved once, with the same answers

- Pin the BinaryExprView.op layout to sparse_hash by SDN rule, build the store once, then build it again with no rules
   - Expected: store.placement_token() equals `sparse_hash`
   - Expected: store.get(5).unwrap() equals `1)  # oracle: the value 1 written to node 5 on the line above`
   - Expected: dflt.placement_token() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin the BinaryExprView.op layout to sparse_hash by SDN rule, build the store once, then build it again with no rules")
val owner = OwnerCellsV1.create()
val rules = [pin_rule("BinaryExprView.op", "sparse_hash")]
var store = attr_store_resolve_v1("compiler.ast", "BinaryExprView", "op", rules, owner).unwrap()
expect(store.placement_token()).to_equal("sparse_hash")
store.set(5, 1)
expect(store.get(5).unwrap()).to_equal(1)  # oracle: the value 1 written to node 5 on the line above
val none: [DataPolicyRuleV1] = []
val dflt = attr_store_resolve_v1("compiler.ast", "BinaryExprView", "op", none, owner).unwrap()
expect(dflt.placement_token()).to_equal("direct")
```

</details>

#### answers identical values and presence for a text-valued attribute on column and hash

- Store, read and retire a text value and an empty text on the column and sparse hash placements
   - Expected: store.has(4) is false
   - Expected: store.set(4, "abc").is_ok() is true
   - Expected: store.set(0, "").is_ok() is true
   - Expected: store.get(4).unwrap() equals `abc`
   - Expected: store.get(0).unwrap() equals ``
   - Expected: store.has(0) is true
   - Expected: store.len() equals `2)  # oracle: nodes 4 and 0 hold values, and the empty text counts as present`
   - Expected: store.retire(4) is true
   - Expected: store.has(4) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Store, read and retire a text value and an empty text on the column and sparse hash placements")
for placement in [AttrPlacementV1.Column, AttrPlacementV1.SparseHash]:
    var store = attr_store_detached_v1<text>("name", placement).unwrap()
    expect(store.has(4)).to_equal(false)
    expect(store.set(4, "abc").is_ok()).to_equal(true)
    expect(store.set(0, "").is_ok()).to_equal(true)
    expect(store.get(4).unwrap()).to_equal("abc")
    expect(store.get(0).unwrap()).to_equal("")
    expect(store.has(0)).to_equal(true)
    expect(store.len()).to_equal(2)  # oracle: nodes 4 and 0 hold values, and the empty text counts as present
    expect(store.retire(4)).to_equal(true)
    expect(store.has(4)).to_equal(false)
```

</details>

#### refuses a detached embedded placement

- Ask for a detached store on the embedded placement
   - Expected: attr_store_detached_v1<i64>("x", AttrPlacementV1.Embedded).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask for a detached store on the embedded placement")
expect(attr_store_detached_v1<i64>("x", AttrPlacementV1.Embedded).is_err()).to_equal(true)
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

- `REQ-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `038eb2c684175b71370114ed93a6a135c756dfbd2e53fb01a3014e91cecef37f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `038eb2c684175b71370114ed93a6a135c756dfbd2e53fb01a3014e91cecef37f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `038eb2c684175b71370114ed93a6a135c756dfbd2e53fb01a3014e91cecef37f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/attribute_schema_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/attribute_schema_v1_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/attribute_schema_v1_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical values, presence and retirement on the embedded placement' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/attribute_schema_v1_spec.spl:81:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical values, presence and retirement on the column placement' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/attribute_schema_v1_spec.spl:84:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical values, presence and retirement on the sparse hash placement' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/attribute_schema_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
