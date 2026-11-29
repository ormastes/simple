# ordered_text_set_spec

> Executable contract for `OrderedTextSet`, the balanced ordered text set (with

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ordered_text_set_spec

Executable contract for `OrderedTextSet`, the balanced ordered text set (with

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/ordered_text_set_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract for `OrderedTextSet`, the balanced ordered text set (with
optional per-key values) in
`src/lib/nogc_sync_mut/src/collections/ordered_text_set.spl`, written for the
collections maintainers who own the ordered representation of the adaptive
text containers (REQ-PSC-002 runtime equivalence across representations). The
spec pins logarithmic height under sorted inserts, rebalancing through left,
right and double rotations, leaf, one-child and two-child removal, values that
stay attached to their keys, and reuse of removed slots under churn.
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/ordered_text_set_spec.spl
Each scenario builds a fresh set, fills it through `insert` or `put_value`, and
reads the result back through `keys`, `len`, `tree_height`, `get_value`,
`entries` and `allocated_slots`.
## Compatibility and limitations
Keys are text compared bytewise. The height bounds are balanced-tree bounds,
not timings. Other key types are covered by `OrderedMap`, and the hash and
linear representations by the adaptive collection specs.
## Verification guidance and troubleshooting
A failure in the insert or rotation scenario means rebalancing no longer keeps
the tree shallow or sorted; a failure in the removal scenario means a leaf,
one-child or two-child delete corrupted ordering or balance; a failure in the
value scenario means a payload detached from its key; a failure in the churn
scenario means removed slots are no longer reused.

## Scenarios

### OrderedTextSet balanced storage

#### keeps sorted inserts logarithmically shallow

- Insert 1024 ascending text keys, the worst case for an unbalanced tree
- Check the length, the height bound and membership of a present and an absent key
   - Expected: tree.len() equals `1024)  # oracle: 1024 distinct keys were inserted`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 1024 ascending text keys, the worst case for an unbalanced tree")
var tree = OrderedTextSet.new()
for index in 0..1024:
    expect(tree.insert("key-{index}")).to_be(true)
step("Check the length, the height bound and membership of a present and an absent key")
expect(tree.len()).to_equal(1024)  # oracle: 1024 distinct keys were inserted
expect(tree.tree_height()).to_be_less_than(20)
expect(tree.contains_key("key-1023")).to_be(true)
expect(tree.contains_key("absent")).to_be(false)
```

</details>

#### preserves keys through left, right, and double rotations

- Insert nine keys in an order that forces left, right and double rotations
- Insert a duplicate and read all keys back in sorted order
   - Expected: tree.keys() equals `["a", "b", "c", "m", "q", "r", "x", "y", "z"]`
   - Expected: tree.len() equals `9)  # oracle: nine distinct keys, the duplicate was refused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert nine keys in an order that forces left, right and double rotations")
var tree = OrderedTextSet.new()
for key in ["m", "a", "z", "c", "b", "y", "x", "q", "r"]:
    expect(tree.insert(key)).to_be(true)
step("Insert a duplicate and read all keys back in sorted order")
expect(tree.insert("c")).to_be(false)
expect(tree.keys()).to_equal(["a", "b", "c", "m", "q", "r", "x", "y", "z"])
expect(tree.len()).to_equal(9)  # oracle: nine distinct keys, the duplicate was refused
```

</details>

#### rebalances leaf, one-child, and two-child removals

- Fill the set with nine keys
- Remove an absent key, then the root, a one-child node and a leaf
- Check the surviving keys, length and height
   - Expected: tree.keys() equals `["b", "c", "q", "r", "x", "z"]`
   - Expected: tree.len() equals `6)  # oracle: nine keys minus the three removed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Fill the set with nine keys")
var tree = OrderedTextSet.new()
for key in ["m", "a", "z", "c", "b", "y", "x", "q", "r"]:
    tree.insert(key)
step("Remove an absent key, then the root, a one-child node and a leaf")
expect(tree.remove("missing")).to_be(false)
expect(tree.remove("m")).to_be(true)
expect(tree.remove("y")).to_be(true)
expect(tree.remove("a")).to_be(true)
step("Check the surviving keys, length and height")
expect(tree.keys()).to_equal(["b", "c", "q", "r", "x", "z"])
expect(tree.len()).to_equal(6)  # oracle: nine keys minus the three removed
expect(tree.tree_height()).to_be_less_than(6)
```

</details>

#### keeps values attached to keys through replacement and two-child removal

- Store four keyed values and replace one of them
- Remove the two-child root and read every remaining value
   - Expected: tree.get_value("q") ?? "" equals `updated`
   - Expected: tree.get_value("a") ?? "" equals `first`
   - Expected: tree.get_value("z") ?? "" equals `last`
   - Expected: tree.entries().len() equals `3)  # oracle: four keys were stored and one was removed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Store four keyed values and replace one of them")
var tree = OrderedTextSet.new()
expect(tree.put_value("m", "middle")).to_be(true)
expect(tree.put_value("a", "first")).to_be(true)
expect(tree.put_value("z", "last")).to_be(true)
expect(tree.put_value("q", "successor")).to_be(true)
expect(tree.put_value("q", "updated")).to_be(false)
step("Remove the two-child root and read every remaining value")
expect(tree.remove("m")).to_be(true)
expect(tree.get_value("m")).to_be_nil()
expect(tree.get_value("q") ?? "").to_equal("updated")
expect(tree.get_value("a") ?? "").to_equal("first")
expect(tree.get_value("z") ?? "").to_equal("last")
expect(tree.entries().len()).to_equal(3)  # oracle: four keys were stored and one was removed
```

</details>

#### reuses removed slots during sustained churn

- Insert 128 keys and record how many slots the set allocated
- Remove all 128 keys, then insert 128 different keys
   - Expected: tree.len() equals `0)  # oracle: all 128 keys were removed`
- Check that the second batch reused the freed slots instead of growing storage
   - Expected: tree.allocated_slots() equals `allocated`
   - Expected: tree.len() equals `128)  # oracle: 128 new keys were inserted into the emptied set`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Insert 128 keys and record how many slots the set allocated")
var tree = OrderedTextSet.new()
for index in 0..128:
    tree.insert("key-{index}")
val allocated = tree.allocated_slots()
step("Remove all 128 keys, then insert 128 different keys")
for index in 0..128:
    expect(tree.remove("key-{index}")).to_be(true)
expect(tree.len()).to_equal(0)  # oracle: all 128 keys were removed
for index in 128..256:
    expect(tree.insert("key-{index}")).to_be(true)
step("Check that the second batch reused the freed slots instead of growing storage")
expect(tree.allocated_slots()).to_equal(allocated)
expect(tree.len()).to_equal(128)  # oracle: 128 new keys were inserted into the emptied set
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
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `18a2037fde937e60568b76912abad5498fc63c1e40bb43900f475724d01f1b69`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `18a2037fde937e60568b76912abad5498fc63c1e40bb43900f475724d01f1b69`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `18a2037fde937e60568b76912abad5498fc63c1e40bb43900f475724d01f1b69`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/nogc_sync_mut/src/collections/ordered_text_set_spec.spl
mirror: src/collections/ordered_text_set_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/ordered_text_set_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/ordered_text_set_spec.spl:37:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps sorted inserts logarithmically shallow' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/ordered_text_set_spec.spl:49:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves keys through left, right, and double rotations' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/ordered_text_set_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rebalances leaf, one-child, and two-child removals' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
