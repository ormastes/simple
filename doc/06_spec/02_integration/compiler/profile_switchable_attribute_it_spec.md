# profile_switchable_attribute_it_spec

> Integration contract for the `@collection_algorithm` source attribute (REQ-PSC-001

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# profile_switchable_attribute_it_spec

Integration contract for the `@collection_algorithm` source attribute (REQ-PSC-001

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/profile_switchable_attribute_it_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Integration contract for the `@collection_algorithm` source attribute (REQ-PSC-001
per-container attribute), owned by the collection-planner and adaptive-collection
maintainers. A source attribute on a typed local, on a class field default, or on
a field default built by a typed factory selects the physical algorithm (linear,
hash or ordered) of exactly that container, while an unattributed sibling keeps
its own default. The spec also pins that an explicit attribute outranks a hot
workload policy and outranks admitted feedback replayed from another run
(REQ-PSC-004 persisted feedback).
## Operator workflow
Run: bin/simple test test/02_integration/compiler/profile_switchable_attribute_it_spec.spl
Each scenario declares attributed and plain containers, inserts a few keys, and
reads `selected_algorithm`, the sorted snapshot and the recorded site id back.
## Compatibility and limitations
Covers `AdaptiveTextSet` and `AdaptiveTextMap` through the interpreter lane.
Generic key families, typed CollectionPlan lowering and native execution are
covered by the system spec for profile-switchable containers. The spec carries
the in-development tag, tracked by the linked bug record.
## Verification guidance and troubleshooting
A failure naming `Linear` for an attributed container means the attribute was
not applied to its declaration; a failure naming `Ordered` or `Hash` for a plain
sibling means the attribute leaked to another container; a failure in the
feedback scenario means admitted profile feedback overrode a source attribute.

## Scenarios

### source collection attributes select one runtime container

#### selects storage for a typed local factory result

- Declare one hash-attributed and one plain text map from the same typed factory
- Insert the same key with a different value into each map
- Check the attributed map selected hash, the plain map stayed linear, and the value is intact
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: chosen.get("a") ?? "" equals `one`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Declare one hash-attributed and one plain text map from the same typed factory")
@collection_algorithm("hash")
var chosen: AdaptiveTextMap = make_attributed_text_map()
var other = make_attributed_text_map()
step("Insert the same key with a different value into each map")
chosen.put("a", "one")
other.put("a", "two")
step("Check the attributed map selected hash, the plain map stayed linear, and the value is intact")
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(chosen.get("a") ?? "").to_equal("one")
```

</details>

#### selects storage for each typed factory field default

- Create two holders whose field default comes from a typed factory
- Fill the first holder's set out of order
- Check both holders selected ordered storage and the first one returns sorted values
   - Expected: first.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: first.items.snapshot_values() equals `["a", "z"]`
   - Expected: second.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: second.items.len() equals `0)  # oracle: this holder never had a key inserted, so its container is empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Create two holders whose field default comes from a typed factory")
var first = FactoryAttributedHolder()
var second = FactoryAttributedHolder()
step("Fill the first holder's set out of order")
first.items.insert("z")
first.items.insert("a")
step("Check both holders selected ordered storage and the first one returns sorted values")
expect(first.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(first.items.snapshot_values()).to_equal(["a", "z"])
expect(second.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(second.items.len()).to_equal(0)  # oracle: this holder never had a key inserted, so its container is empty
```

</details>

#### selects ordered storage for one directly constructed text map

- Declare one ordered-attributed and one plain directly constructed text map
- Insert keys out of order into the attributed map and one key into the plain map
- Check the attributed map is ordered and sorted, and the plain map stayed linear
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: chosen.keys() equals `["a", "z"]`
   - Expected: chosen.get("a") ?? "" equals `first`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Declare one ordered-attributed and one plain directly constructed text map")
@collection_algorithm("ordered")
var chosen = AdaptiveTextMap.new()
var other = AdaptiveTextMap.new()
step("Insert keys out of order into the attributed map and one key into the plain map")
chosen.put("z", "last")
chosen.put("a", "first")
other.put("z", "other")
step("Check the attributed map is ordered and sorted, and the plain map stayed linear")
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(chosen.keys()).to_equal(["a", "z"])
expect(chosen.get("a") ?? "").to_equal("first")
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### applies an ordered map field default to each new holder

- Create two holders whose map field default carries an ordered attribute
- Fill the first holder's map out of order
- Check the first holder is ordered and sorted, and the untouched holder is empty but still ordered
   - Expected: holder.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: holder.items.keys() equals `["a", "z"]`
   - Expected: other.items.len() equals `0)  # oracle: this holder never had a key inserted, so its container is empty`
   - Expected: other.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Create two holders whose map field default carries an ordered attribute")
var holder = AttributedMapHolder()
var other = AttributedMapHolder()
step("Fill the first holder's map out of order")
holder.items.put("z", "last")
holder.items.put("a", "first")
step("Check the first holder is ordered and sorted, and the untouched holder is empty but still ordered")
expect(holder.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(holder.items.keys()).to_equal(["a", "z"])
expect(other.items.len()).to_equal(0)  # oracle: this holder never had a key inserted, so its container is empty
expect(other.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### applies a field attribute to its default container

- Create two holders whose set field default carries an ordered attribute
- Fill the first holder's set out of order
- Check the first holder is ordered, sorted and reports its field site id, and the untouched holder is empty but ordered
   - Expected: holder.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: holder.items.snapshot_values() equals `["a", "z"]`
   - Expected: other_holder.items.len() equals `0)  # oracle: this holder never had a key inserted, so its container is empty`
   - Expected: other_holder.items.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Create two holders whose set field default carries an ordered attribute")
var holder = AttributedHolder()
var other_holder = AttributedHolder()
step("Fill the first holder's set out of order")
holder.items.insert("z")
holder.items.insert("a")
step("Check the first holder is ordered, sorted and reports its field site id, and the untouched holder is empty but ordered")
expect(holder.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(holder.items.snapshot_values()).to_equal(["a", "z"])
expect(holder.items.observation().site_id).to_contain("/AttributedHolder/items#")
expect(other_holder.items.len()).to_equal(0)  # oracle: this holder never had a key inserted, so its container is empty
expect(other_holder.items.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### keeps the attributed set ordered while another set stays linear

- Declare an ordered-attributed set and a plain set under the same policy with explicit site ids
- Insert the same two keys out of order into both sets
- Check the attributed set is ordered with its own site id, and the plain set stayed linear
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: chosen.snapshot_values() equals `["a", "z"]`
   - Expected: chosen.observation().site_id equals `ast://attribute/chosen#stable`
   - Expected: other.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: other.snapshot_values() equals `["a", "z"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Declare an ordered-attributed set and a plain set under the same policy with explicit site ids")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
@collection_algorithm("ordered")
var chosen = AdaptiveTextSet.with_site_and_target(policy, "ast://attribute/chosen#stable", "x86_64-v3")
var other = AdaptiveTextSet.with_site_and_target(policy, "ast://attribute/other#stable", "x86_64-v3")
step("Insert the same two keys out of order into both sets")
chosen.insert("z")
chosen.insert("a")
other.insert("z")
other.insert("a")
step("Check the attributed set is ordered with its own site id, and the plain set stayed linear")
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(chosen.snapshot_values()).to_equal(["a", "z"])
expect(chosen.observation().site_id).to_equal("ast://attribute/chosen#stable")
expect(other.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(other.snapshot_values()).to_equal(["a", "z"])
```

</details>

#### lets an explicit linear attribute override a hot workload

- Declare a linear-attributed set under a policy that promotes after one lookup
- Insert two keys and perform one lookup, which the policy would otherwise treat as hot
- Check the attributed set stayed linear and kept its ast site id
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Declare a linear-attributed set under a policy that promotes after one lookup")
val policy = AdaptiveSetProfile(linear_size_limit: 1, lookup_promotion_count: 1, allow_hash: true)
@collection_algorithm("linear")
var chosen = AdaptiveTextSet.with_profile(policy)
step("Insert two keys and perform one lookup, which the policy would otherwise treat as hot")
chosen.insert("a")
chosen.insert("b")
step("Check the attributed set stayed linear and kept its ast site id")
expect(chosen.contains("a")).to_be(true)
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(chosen.observation().site_id).to_start_with("ast://")
```

</details>

#### preserves a source attribute over admitted feedback from another run

- Serialize admitted feedback that says the site is hot, and load it into a prepared index
- Adapt the attributed set with the prepared feedback and insert a key
- Check the source attribute kept the set linear despite the hot feedback
   - Expected: chosen.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Serialize admitted feedback that says the site is hot, and load it into a prepared index")
val prior = AdaptiveSetWorkloadProfile(site_id: "ast://attribute/forced#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", [], [prior])
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
val index = sprof_build_collection_set_index(loaded)
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
@collection_algorithm("linear")
var chosen = AdaptiveTextSet.with_site_and_target(policy, "ast://attribute/forced#stable", "x86_64-v3")
step("Adapt the attributed set with the prepared feedback and insert a key")
chosen = sprof_adapt_text_set_with_prepared_profile(chosen, index)
chosen.insert("a")
step("Check the source attribute kept the set linear despite the hot feedback")
expect(chosen.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8818fd4737dc8f5c80ff82824f39db7e28dcc40cc5f9ee1b886e5e2e24bc26ea`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8818fd4737dc8f5c80ff82824f39db7e28dcc40cc5f9ee1b886e5e2e24bc26ea`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8818fd4737dc8f5c80ff82824f39db7e28dcc40cc5f9ee1b886e5e2e24bc26ea`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/profile_switchable_attribute_it_spec.spl
mirror: doc/06_spec/02_integration/compiler/profile_switchable_attribute_it_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/profile_switchable_attribute_it_spec.spl:63:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'selects storage for a typed local factory result' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/profile_switchable_attribute_it_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'selects storage for each typed factory field default' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/profile_switchable_attribute_it_spec.spl:91:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'selects ordered storage for one directly constructed text map' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/profile_switchable_attribute_it_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
