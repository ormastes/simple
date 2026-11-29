# collection_contracts_mcdc_spec

> collection_contracts declares what each supported collection type promises (family,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_contracts_mcdc_spec

collection_contracts declares what each supported collection type promises (family,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
collection_contracts declares what each supported collection type promises (family,
iteration order, key contract), maps method names to semantic operations, builds
stable creation-origin identities, and counts operations with an invariant that only
committed changes move cardinality. Readers are compiler and profile authors who
consume those contracts.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.spl
## Compatibility and limitations
Origins are built only for sites that collection_feedback itself would produce for the
same declaration; a foreign site is refused rather than adopted.
## Verification guidance and troubleshooting
A RED mapping scenario names the type and method; a RED origin scenario means the site
stem or declaration hash shape changed in collection_feedback.

## Scenarios

### Collection semantic contracts

#### describes each supported type and refuses an unknown one

- Look up every supported type and an unsupported one
- Verify family, order and key contract of each
   - Expected: map.family equals `CollectionFamily.Map`
   - Expected: map.order equals `CollectionIterationOrder.KeySortedElseInsertion`
   - Expected: set.family equals `CollectionFamily.Set`
   - Expected: text_map.key_contract equals `CollectionKeyContract.TextKey`
   - Expected: text_set.order equals `CollectionIterationOrder.KeySorted`
   - Expected: generic.key_contract equals `CollectionKeyContract.HashEq`
   - Expected: dict.order equals `CollectionIterationOrder.BackendDependent`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Look up every supported type and an unsupported one")
val map = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_MAP).unwrap()
val set = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_SET).unwrap()
val text_map = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_MAP).unwrap()
val text_set = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_SET).unwrap()
val generic = collection_semantic_contract_v1(COLLECTION_TYPE_GENERIC_MAP).unwrap()
val dict = collection_semantic_contract_v1(COLLECTION_TYPE_BUILTIN_DICT).unwrap()
step("Verify family, order and key contract of each")
expect(map.family).to_equal(CollectionFamily.Map)
expect(map.order).to_equal(CollectionIterationOrder.KeySortedElseInsertion)
expect(set.family).to_equal(CollectionFamily.Set)
expect(text_map.key_contract).to_equal(CollectionKeyContract.TextKey)
expect(text_set.order).to_equal(CollectionIterationOrder.KeySorted)
expect(generic.key_contract).to_equal(CollectionKeyContract.HashEq)
expect(generic.reports_insert_outcome).to_be(false)  # oracle: Map.insert returns nothing
expect(dict.order).to_equal(CollectionIterationOrder.BackendDependent)
expect(dict.reports_erase_outcome).to_be(false)
expect(map.duplicates).to_be(false)
expect(collection_semantic_contract_v1("other.Type").is_none()).to_be(true)
```

</details>

#### maps methods to semantic operations per family

- Map every known method of each type and some unknown ones
- Verify the operation name of each pair
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_MAP, pair.0).unwrap()) equals `pair.1`
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_MAP, pair.0).unwrap()) equals `pair.1`
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_SET, pair.0).unwrap()) equals `pair.1`
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_SET, pair.0).unwrap()) equals `pair.1`
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_GENERIC_MAP, pair.0).unwrap()) equals `pair.1`
   - Expected: collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_BUILTIN_DICT, pair.0).unwrap()) equals `pair.1`
- Verify unknown methods and unknown types map to nothing
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Map every known method of each type and some unknown ones")
val map_cases = [("get", "lookup"), ("contains_key", "contains"), ("put", "insert_or_replace"),
    ("remove", "erase"), ("clear", "clear"), ("len", "len"), ("keys", "iterate"), ("entries", "iterate")]
val set_cases = [("contains", "contains"), ("insert", "insert_if_absent"), ("remove", "erase"),
    ("clear", "clear"), ("len", "len"), ("snapshot_values", "iterate")]
val generic_cases = [("get", "lookup"), ("get_or_default", "lookup"), ("has", "contains"), ("insert", "insert_or_replace"),
    ("insert_if_absent", "insert_if_absent"), ("remove", "erase"), ("clear", "clear"), ("len", "len"),
    ("is_empty", "len"), ("keys", "iterate"), ("values", "iterate"), ("entries", "iterate"), ("for_each", "iterate")]
val dict_cases = [("get", "lookup"), ("get_or", "lookup"), ("index_get", "lookup"), ("has", "contains"),
    ("contains", "contains"), ("contains_key", "contains"), ("set", "insert_or_replace"), ("insert", "insert_or_replace"),
    ("index_set", "insert_or_replace"), ("setdefault", "insert_if_absent"), ("remove", "erase"), ("delete", "erase"),
    ("clear", "clear"), ("len", "len"), ("length", "len"), ("is_empty", "len"), ("keys", "iterate"),
    ("values", "iterate"), ("entries", "iterate"), ("items", "iterate"), ("for_each", "iterate"), ("each", "iterate")]
step("Verify the operation name of each pair")
for pair in map_cases:
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_MAP, pair.0).unwrap())).to_equal(pair.1)
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_MAP, pair.0).unwrap())).to_equal(pair.1)
for pair in set_cases:
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_SET, pair.0).unwrap())).to_equal(pair.1)
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_SET, pair.0).unwrap())).to_equal(pair.1)
for pair in generic_cases:
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_GENERIC_MAP, pair.0).unwrap())).to_equal(pair.1)
for pair in dict_cases:
    expect(collection_semantic_op_name(collection_semantic_op_v1(COLLECTION_TYPE_BUILTIN_DICT, pair.0).unwrap())).to_equal(pair.1)
step("Verify unknown methods and unknown types map to nothing")
expect(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_MAP, "frobnicate").is_none()).to_be(true)
expect(collection_semantic_op_v1(COLLECTION_TYPE_ADAPTIVE_SET, "frobnicate").is_none()).to_be(true)
expect(collection_semantic_op_v1(COLLECTION_TYPE_GENERIC_MAP, "frobnicate").is_none()).to_be(true)
expect(collection_semantic_op_v1(COLLECTION_TYPE_BUILTIN_DICT, "frobnicate").is_none()).to_be(true)
expect(collection_semantic_op_v1("other.Type", "get").is_none()).to_be(true)
```

</details>

### Collection creation origins

#### fingerprints declarations and types independent of spacing

- Fingerprint a declaration twice with different spacing and a type with and without spaces
- Verify equality and prefixes
   - Expected: one equals `two`
   - Expected: tight equals `loose`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Fingerprint a declaration twice with different spacing and a type with and without spaces")
val one = collection_declaration_token_fingerprint("var xs = AdaptiveSet.new()")
val two = collection_declaration_token_fingerprint("var  xs  =  AdaptiveSet.new()")
val three = collection_declaration_token_fingerprint("var ys = AdaptiveSet.new()")
val tight = collection_type_fingerprint_v1("AdaptiveMap", ["i64", "text"])
val loose = collection_type_fingerprint_v1("AdaptiveMap", ["i64 ", "\ttext"])
step("Verify equality and prefixes")
expect(one).to_equal(two)
expect(one).to_not_equal(three)
expect(one.starts_with("tok-v1-fnv64:")).to_be(true)
expect(tight).to_equal(loose)
expect(tight.starts_with("ctype-fnv64:")).to_be(true)
```

</details>

#### builds an origin only for a site this declaration produced

- Build origins for a local, a field, a label and several foreign or malformed sites
- Verify identities and refusals
   - Expected: repeated.origin_id equals `good.origin_id)  # oracle: the ordinal suffix is not part of the identity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Build origins for a local, a field, a label and several foreign or malformed sites")
val good = collection_origin_v1(local_site("m", "f", "xs"), "m", "f", "xs", CollectionCreationKind.Local, DECL, "ty").unwrap()
val field_site = parser_collection_site_stem("m", "f", "xs", true) + "#" + parser_collection_declaration_hash(DECL)
val field = collection_origin_v1(field_site, "m", "f", "xs", CollectionCreationKind.Field, DECL, "ty").unwrap()
val repeated = collection_origin_v1(local_site("m", "f", "xs") + ":1", "m", "f", "xs", CollectionCreationKind.Local, DECL, "ty").unwrap()
val labelled = collection_origin_v1("ast://m/label/sym.table", "m", "f", "xs", CollectionCreationKind.Local, DECL, "ty").unwrap()
val no_binding = collection_origin_v1(local_site("m", "f", "xs"), "m", "f", "", CollectionCreationKind.Local, DECL, "ty")
val no_type = collection_origin_v1(local_site("m", "f", "xs"), "m", "f", "xs", CollectionCreationKind.Local, DECL, "")
val bad_label = collection_origin_v1("ast://m/label/bad label", "m", "f", "xs", CollectionCreationKind.Local, DECL, "ty")
val foreign = collection_origin_v1(local_site("other", "f", "xs"), "m", "f", "xs", CollectionCreationKind.Local, DECL, "ty")
val edited = collection_origin_v1(local_site("m", "f", "xs"), "m", "f", "xs", CollectionCreationKind.Local, "var xs = AdaptiveMap.new()", "ty")
step("Verify identities and refusals")
expect(good.origin_id.starts_with("corigin-v1:")).to_be(true)
expect(field.origin_id).to_not_equal(good.origin_id)  # oracle: creation kind is part of the identity
expect(repeated.origin_id).to_equal(good.origin_id)  # oracle: the ordinal suffix is not part of the identity
expect(labelled.origin_id.starts_with("corigin-v1:label:")).to_be(true)
expect(no_binding.unwrap_err()).to_contain("binding name")
expect(no_type.unwrap_err()).to_contain("type fingerprint")
expect(bad_label.unwrap_err()).to_contain("invalid label")
expect(foreign.unwrap_err()).to_contain("does not belong")
expect(edited.unwrap_err()).to_contain("not hashed from this declaration")
```

</details>

#### numbers repeated origin ids in parse order

- Number three origins where the first two share an id
- Verify only the repeat gets an ordinal
   - Expected: numbered[0].origin_id equals `a`
   - Expected: numbered[1].origin_id equals `"a:1")  # oracle: second use of the id gets ordinal 1`
   - Expected: numbered[2].origin_id equals `b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Number three origins where the first two share an id")
val numbered = collection_origins_v1_number([origin_with("a", "x"), origin_with("a", "y"), origin_with("b", "z")])
step("Verify only the repeat gets an ordinal")
expect(numbered[0].origin_id).to_equal("a")
expect(numbered[1].origin_id).to_equal("a:1")  # oracle: second use of the id gets ordinal 1
expect(numbered[2].origin_id).to_equal("b")
```

</details>

#### remaps an origin across a source edit and says when it cannot

- Remap with an exact match, a duplicate exact match, a renamed id, a claimed sibling, ambiguity and a vanished origin
- Verify the kind of each outcome
   - Expected: collection_origin_remap_kind(exact) equals `exact`
   - Expected: collection_origin_remap_kind(dup) equals `ambiguous`
   - Expected: collection_origin_remap_kind(renamed) equals `remapped`
   - Expected: collection_origin_remap_kind(claimed) equals `"lost")  # oracle: the only candidate belongs to a surviving sibling`
   - Expected: collection_origin_remap_kind(twin) equals `ambiguous`
   - Expected: collection_origin_remap_kind(gone) equals `lost`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Remap with an exact match, a duplicate exact match, a renamed id, a claimed sibling, ambiguity and a vanished origin")
val old = origin_with("old", "xs")
val exact = collection_origin_remap_v1(old, [old], [origin_with("old", "xs")])
val dup = collection_origin_remap_v1(old, [old], [origin_with("old", "xs"), origin_with("old", "xs")])
val renamed = collection_origin_remap_v1(old, [old], [origin_with("new", "xs")])
val sibling = origin_with("sib", "xs")
val claimed = collection_origin_remap_v1(old, [old, sibling], [origin_with("sib", "xs")])
val twin = collection_origin_remap_v1(old, [old], [origin_with("n1", "xs"), origin_with("n2", "xs")])
val gone = collection_origin_remap_v1(old, [old], [origin_with("zzz", "different")])
step("Verify the kind of each outcome")
expect(collection_origin_remap_kind(exact)).to_equal("exact")
expect(collection_origin_remap_kind(dup)).to_equal("ambiguous")
expect(collection_origin_remap_kind(renamed)).to_equal("remapped")
expect(collection_origin_remap_kind(claimed)).to_equal("lost")  # oracle: the only candidate belongs to a surviving sibling
expect(collection_origin_remap_kind(twin)).to_equal("ambiguous")
expect(collection_origin_remap_kind(gone)).to_equal("lost")
match renamed:
    case CollectionOriginRemapV1.Remapped(_, new_id): expect(new_id).to_equal("new")
    case _: fail("expected a remapped origin")
```

</details>

#### keeps a different module, owner, binding, kind or type apart when remapping

- Remap against candidates that differ in exactly one identity field
- Verify nothing matched
   - Expected: collection_origin_remap_kind(none) equals `lost`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Remap against candidates that differ in exactly one identity field")
val old = origin_with("old", "xs")
var other_module = origin_with("c1", "xs")
other_module.module_key = "other"
var other_owner = origin_with("c2", "xs")
other_owner.owner_path = "g"
var other_kind = origin_with("c3", "xs")
other_kind.creation_kind = CollectionCreationKind.Field
var other_type = origin_with("c4", "xs")
other_type.type_fingerprint = "different"
val none = collection_origin_remap_v1(old, [old], [other_module, other_owner, other_kind, other_type, origin_with("c5", "ys")])
step("Verify nothing matched")
expect(collection_origin_remap_kind(none)).to_equal("lost")
```

</details>

### Collection operation counts

#### counts lookups and rejects an outcome the operation cannot produce

- Record hits and misses for lookup and contains, then an impossible outcome
- Verify the counters and the refusal
   - Expected: counts.lookup_hit equals `1`
   - Expected: counts.lookup_miss equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Record hits and misses for lookup and contains, then an impossible outcome")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.Lookup, CollectionOpOutcome.Hit).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Contains, CollectionOpOutcome.Miss).unwrap()
val bad = collection_counts_record(counts, CollectionSemanticOp.Lookup, CollectionOpOutcome.NewKey)
step("Verify the counters and the refusal")
expect(counts.lookup_hit).to_equal(1)
expect(counts.lookup_miss).to_equal(1)
expect(bad.unwrap_err()).to_contain("cannot produce outcome")
```

</details>

#### moves cardinality only on committed inserts and erases

- Insert a new key, replace it, insert-if-absent a present and a new key, then erase
- Verify the counters
   - Expected: counts.insert_attempt equals `4)  # oracle: four insert operations`
   - Expected: counts.insert_new_key equals `2`
   - Expected: counts.replace_value equals `1`
   - Expected: counts.erase_attempt equals `2`
   - Expected: counts.erase_existing_key equals `1`
   - Expected: counts.cardinality equals `1)  # oracle: two new keys minus one removal`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Insert a new key, replace it, insert-if-absent a present and a new key, then erase")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.Replaced).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.Present).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Erase, CollectionOpOutcome.Absent).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Erase, CollectionOpOutcome.Removed).unwrap()
step("Verify the counters")
expect(counts.insert_attempt).to_equal(4)  # oracle: four insert operations
expect(counts.insert_new_key).to_equal(2)
expect(counts.replace_value).to_equal(1)
expect(counts.erase_attempt).to_equal(2)
expect(counts.erase_existing_key).to_equal(1)
expect(counts.cardinality).to_equal(1)  # oracle: two new keys minus one removal
```

</details>

#### rejects impossible outcomes for inserts and erases

- Offer a lookup outcome to every mutating operation and erase from an empty collection
- Verify each refusal


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Offer a lookup outcome to every mutating operation and erase from an empty collection")
val empty = collection_counts_new()
val replace_bad = collection_counts_record(empty, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.Hit)
val absent_bad = collection_counts_record(empty, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.Replaced)
val erase_bad = collection_counts_record(empty, CollectionSemanticOp.Erase, CollectionOpOutcome.Hit)
val erase_empty = collection_counts_record(empty, CollectionSemanticOp.Erase, CollectionOpOutcome.Removed)
step("Verify each refusal")
expect(replace_bad.is_err()).to_be(true)
expect(absent_bad.is_err()).to_be(true)
expect(erase_bad.is_err()).to_be(true)
expect(erase_empty.unwrap_err()).to_contain("empty collection")
```

</details>

#### counts clear, len and iterate and refuses anything but Done

- Fill, then clear, take a length and iterate; then offer wrong outcomes
- Verify the counters and the refusals
   - Expected: counts.clear_count equals `1`
   - Expected: counts.scan_start equals `1`
   - Expected: counts.cardinality equals `0)  # oracle: clear empties the collection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Fill, then clear, take a length and iterate; then offer wrong outcomes")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Len, CollectionOpOutcome.Done).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Iterate, CollectionOpOutcome.Done).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Clear, CollectionOpOutcome.Done).unwrap()
step("Verify the counters and the refusals")
expect(counts.clear_count).to_equal(1)
expect(counts.scan_start).to_equal(1)
expect(counts.cardinality).to_equal(0)  # oracle: clear empties the collection
expect(collection_counts_record(counts, CollectionSemanticOp.Clear, CollectionOpOutcome.Hit).is_err()).to_be(true)
expect(collection_counts_record(counts, CollectionSemanticOp.Len, CollectionOpOutcome.Hit).is_err()).to_be(true)
expect(collection_counts_record(counts, CollectionSemanticOp.Iterate, CollectionOpOutcome.Hit).is_err()).to_be(true)
```

</details>

#### counts maintenance without changing cardinality and refuses impossible re-insert counts

- Record maintenance for a collection of two keys with valid and invalid re-insert counts
- Verify the counters and the refusals
   - Expected: rebuilt.maintenance_events equals `1`
   - Expected: rebuilt.maintenance_reinserted equals `2`
   - Expected: rebuilt.cardinality equals `2)  # oracle: maintenance is not a user insertion`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Record maintenance for a collection of two keys with valid and invalid re-insert counts")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
val rebuilt = collection_counts_record_maintenance(counts, 2).unwrap()
val negative = collection_counts_record_maintenance(counts, -1)
val too_many = collection_counts_record_maintenance(counts, 3)
step("Verify the counters and the refusals")
expect(rebuilt.maintenance_events).to_equal(1)
expect(rebuilt.maintenance_reinserted).to_equal(2)
expect(rebuilt.cardinality).to_equal(2)  # oracle: maintenance is not a user insertion
expect(negative.is_none()).to_be(true)
expect(too_many.is_none()).to_be(true)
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

- `REQ-PSC-007`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e1a32d92627afbb41e3710d61dad684b28370dde1404e0a5f7e41f22905f13e2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e1a32d92627afbb41e3710d61dad684b28370dde1404e0a5f7e41f22905f13e2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e1a32d92627afbb41e3710d61dad684b28370dde1404e0a5f7e41f22905f13e2`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 10 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_contracts_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
