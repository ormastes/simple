# collection_origin_identity_spec

> Executable spec of the C1 collection contracts for the owners of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 35 | 35 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_origin_identity_spec

Executable spec of the C1 collection contracts for the owners of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/collection_origin_identity_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the C1 collection contracts for the owners of
`src/compiler/35.semantics/perf_facts`. It covers four things:
- semantic contracts per resolved collection type;
- mapping methods to semantic operation IDs;
- creation origins, including stable IDs and remap rejection;
- the operation-accounting oracle.
## Operator workflow
Run: `simple test test/01_unit/compiler/semantics/collection_origin_identity_spec.spl`.
All inputs are plain text and records, so the spec needs no parser state, no
capture externs and no profile file.
## Compatibility and limitations
Origins are built from the same site components as
`compiler.frontend.core.collection_feedback`. The legacy `ast://` site ID is
kept and checked, never replaced. Plan:
`doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md` §21 (C1).
## Verification guidance and troubleshooting
- A stable-ID failure means whitespace or a comment changed the origin
  fingerprint.
- A remap failure means an ambiguous or lost origin was silently accepted.
- An accounting failure names the counter that a duplicate insert, failed
  erase, value replacement or resize reinsert moved wrongly.

## Scenarios

### collection semantic contracts

#### describes adaptive maps as key-sorted maps that report insert outcomes

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
val contract = collection_semantic_contract_v1(ADAPTIVE_MAP) ?? panic("no contract")
expect(contract.family == CollectionFamily.Map).to_equal(true)
expect(contract.order == CollectionIterationOrder.KeySortedElseInsertion).to_equal(true)
expect(contract.reports_insert_outcome).to_equal(true)
expect(contract.duplicates).to_equal(false)
```

</details>

#### marks builtin Dict iteration order as backend dependent

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val contract = collection_semantic_contract_v1(BUILTIN_DICT) ?? panic("no contract")
expect(contract.order == CollectionIterationOrder.BackendDependent).to_equal(true)
expect(contract.reports_insert_outcome).to_equal(false)
expect(contract.reports_erase_outcome).to_equal(false)
```

</details>

#### says generic Map reports erase but not insert outcomes

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val contract = collection_semantic_contract_v1(GENERIC_MAP) ?? panic("no contract")
expect(contract.reports_insert_outcome).to_equal(false)
expect(contract.reports_erase_outcome).to_equal(true)
```

</details>

#### has no contract for an unknown or same-named user type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(collection_semantic_contract_v1("app.mine.AdaptiveMap").?).to_equal(false)
```

</details>

### semantic operation IDs

#### maps differently spelled inserts of every map family to one operation

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
expect(cc_op_name(collection_semantic_op_v1(ADAPTIVE_MAP, "put"))).to_equal("insert_or_replace")
expect(cc_op_name(collection_semantic_op_v1(GENERIC_MAP, "insert"))).to_equal("insert_or_replace")
expect(cc_op_name(collection_semantic_op_v1(BUILTIN_DICT, "index_set"))).to_equal("insert_or_replace")
expect(cc_op_name(collection_semantic_op_v1(BUILTIN_DICT, "set"))).to_equal("insert_or_replace")
```

</details>

#### maps the same spelling to different operations on different families

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(cc_op_name(collection_semantic_op_v1(ADAPTIVE_SET, "insert"))).to_equal("insert_if_absent")
expect(cc_op_name(collection_semantic_op_v1(GENERIC_MAP, "insert"))).to_equal("insert_or_replace")
```

</details>

#### does not treat maintenance or unknown methods as semantic operations

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(cc_op_name(collection_semantic_op_v1(GENERIC_MAP, "rehash"))).to_equal("none")
expect(cc_op_name(collection_semantic_op_v1(ADAPTIVE_MAP, "promote_to_ordered"))).to_equal("none")
expect(cc_op_name(collection_semantic_op_v1("app.mine.Thing", "get"))).to_equal("none")
```

</details>

#### leaves compound bulk edits and internal readers unmapped

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(cc_op_name(collection_semantic_op_v1(GENERIC_MAP, "merge"))).to_equal("none")
expect(cc_op_name(collection_semantic_op_v1(BUILTIN_DICT, "extend"))).to_equal("none")
expect(cc_op_name(collection_semantic_op_v1(ADAPTIVE_MAP, "storage_get"))).to_equal("none")
```

</details>

### collection site IDs

#### keeps the exact legacy site ID strings

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
expect(parser_collection_site_stem("app/probe.spl", "main", "hot", false)).to_equal("ast://app/probe.spl/main/local/hot")
expect(parser_collection_site_stem("app/probe.spl", "", "hot", false)).to_equal("ast://app/probe.spl/local/hot")
expect(parser_collection_site_stem("app/probe.spl", "Store", "values", true)).to_equal("ast://app/probe.spl/Store/values")
expect(parser_collection_site_stem("app/probe.spl", "", "values", true)).to_equal("ast://app/probe.spl/values")
```

</details>

#### numbers repeated local sites and leaves field sites unnumbered

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
parser_collection_site_reset()
val previous = parser_collection_site_owner_push("main")
val first = parser_collection_local_site_id("app/probe.spl", "hot", "7")
val second = parser_collection_local_site_id("app/probe.spl", "hot", "7")
val field = parser_collection_field_site_id("app/probe.spl", "values", "9")
parser_collection_site_owner_restore(previous)
parser_collection_site_reset()
expect(first).to_equal("ast://app/probe.spl/main/local/hot#7")
expect(second).to_equal("ast://app/probe.spl/main/local/hot#7:1")
expect(field).to_equal("ast://app/probe.spl/main/values#9")
```

</details>

### Collection origin identity

#### keeps the same origin id across a whitespace-only edit of the enclosing function

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003 REQ-PSC-004
val a = cc_local_origin("var hot: AdaptiveMap<i64, text> = AdaptiveMap.new()")
val b = cc_local_origin("var  hot :AdaptiveMap<i64,text>   =  AdaptiveMap.new(  )  # hot path")
expect(a.origin_id).to_equal(b.origin_id)
expect(a.origin_id.starts_with("corigin-v1:")).to_equal(true)
```

</details>

#### changes the origin ID when the declaration's tokens change

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val a = cc_local_origin("var hot: AdaptiveMap<i64, text> = AdaptiveMap.new()")
val b = cc_local_origin("var hot: AdaptiveMap<i64, text> = AdaptiveMap.with_profile(p)")
expect(a.origin_id == b.origin_id).to_equal(false)
```

</details>

#### changes the origin ID when a string literal in the declaration changes

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val a = cc_local_origin("var hot = AdaptiveMap.with_site(\"a\")")
val b = cc_local_origin("var hot = AdaptiveMap.with_site(\"b\")")
expect(a.origin_id == b.origin_id).to_equal(false)
```

</details>

#### builds field origins distinct from local origins

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val declaration = "values: AdaptiveMap<i64, text> = AdaptiveMap.new()"
val field = cc_origin("Store", "values", CollectionCreationKind.Field, declaration, ["i64", "text"])
val local = cc_origin("Store", "values", CollectionCreationKind.Local, declaration, ["i64", "text"])
expect(field.legacy_site_id.starts_with("ast://app/probe.spl/Store/values#")).to_equal(true)
expect(field.origin_id == local.origin_id).to_equal(false)
```

</details>

#### rejects a site whose hash was not taken from this declaration

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val declaration = "var hot = AdaptiveMap.new()"
val site = parser_collection_site_stem("app/probe.spl", "main", "hot", false) + "#123"
val result = collection_origin_v1(site, "app/probe.spl", "main", "hot",
    CollectionCreationKind.Local, declaration, "t")
expect(result.is_err()).to_equal(true)
```

</details>

#### accepts an ordinal suffix on a matching site hash

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val declaration = "var hot = AdaptiveMap.new()"
val site = parser_collection_site_stem("app/probe.spl", "main", "hot", false) + "#{parser_collection_declaration_hash(declaration)}:2"
val result = collection_origin_v1(site, "app/probe.spl", "main", "hot",
    CollectionCreationKind.Local, declaration, "t")
expect(result.is_ok()).to_equal(true)
```

</details>

#### keeps a labeled origin across any edit of the declaration

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val before = collection_origin_v1("ast://app/probe.spl/label/parser.symbols", "app/probe.spl",
    "main", "hot", CollectionCreationKind.Local, "var hot = AdaptiveMap.new()", "t")
val after = collection_origin_v1("ast://app/probe.spl/label/parser.symbols", "app/probe.spl",
    "main", "hot", CollectionCreationKind.Local, "var hot = AdaptiveMap.with_profile(p)", "t")
match before:
    case Ok(a):
        match after:
            case Ok(b): expect(a.origin_id).to_equal(b.origin_id)
            case Err(message): expect(message).to_equal("edited labeled origin accepted")
    case Err(message): expect(message).to_equal("labeled origin accepted")
```

</details>

#### rejects a legacy site ID that does not belong to the declared components

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = collection_origin_v1(
    "ast://app/other.spl/main/local/hot#123", "app/probe.spl", "main", "hot",
    CollectionCreationKind.Local, "var hot = AdaptiveMap.new()", "t")
expect(result.is_err()).to_equal(true)
```

</details>

#### fingerprints generic specializations by canonical type arguments

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val a = collection_type_fingerprint_v1(ADAPTIVE_MAP, ["i64", "text"])
val b = collection_type_fingerprint_v1(ADAPTIVE_MAP, [" i64 ", "text "])
val swapped = collection_type_fingerprint_v1(ADAPTIVE_MAP, ["text", "i64"])
val other = collection_type_fingerprint_v1(GENERIC_MAP, ["i64", "text"])
expect(a).to_equal(b)
expect(a == swapped).to_equal(false)
expect(a == other).to_equal(false)
```

</details>

#### numbers identical origins in parse order

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val first = cc_local_origin("var hot = AdaptiveMap.new()")
val second = cc_local_origin("var hot = AdaptiveMap.new()")
val numbered = collection_origins_v1_number([first, second])
expect(numbered[0].origin_id == numbered[1].origin_id).to_equal(false)
expect(numbered[1].origin_id).to_equal(numbered[0].origin_id + ":1")
```

</details>

### origin remapping

#### keeps an exact match

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val result = collection_origin_remap_v1(old, [old], [old])
expect(collection_origin_remap_kind(result)).to_equal("exact")
```

</details>

#### remaps an edited declaration when exactly one candidate remains

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val edited = cc_local_origin("var hot = AdaptiveMap.with_profile(p)")
val result = collection_origin_remap_v1(old, [old], [edited])
expect(collection_origin_remap_kind(result)).to_equal("remapped")
```

</details>

#### rejects an ambiguous remap instead of guessing

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val edited = collection_origins_v1_number([
    cc_local_origin("var hot = AdaptiveMap.with_profile(p)"),
    cc_local_origin("var hot = AdaptiveMap.with_profile(q)")
])
val result = collection_origin_remap_v1(old, [old], edited)
expect(collection_origin_remap_kind(result)).to_equal("ambiguous")
```

</details>

#### rejects an exact ID that appears twice

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val result = collection_origin_remap_v1(old, [old], [old, old])
expect(collection_origin_remap_kind(result)).to_equal("ambiguous")
```

</details>

#### reports a lost origin instead of guessing

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val result = collection_origin_remap_v1(old, [old], [])
expect(collection_origin_remap_kind(result)).to_equal("lost")
```

</details>

#### does not remap across owner, binding kind or type specialization

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val old = cc_local_origin("var hot = AdaptiveMap.new()")
val other_owner = cc_origin("helper", "hot", CollectionCreationKind.Local, "var hot = AdaptiveMap.with_profile(p)", ["i64", "text"])
val other_kind = cc_origin("main", "hot", CollectionCreationKind.Field, "hot = AdaptiveMap.with_profile(p)", ["i64", "text"])
val other_type = cc_origin("main", "hot", CollectionCreationKind.Local, "var hot = AdaptiveMap.with_profile(p)", ["text", "i64"])
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_owner]))).to_equal("lost")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_kind]))).to_equal("lost")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_type]))).to_equal("lost")
```

</details>

#### does not give a deleted origin's identity to a surviving sibling

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val deleted = cc_local_origin("var hot = AdaptiveMap.new()")
val survivor = cc_local_origin("var hot = AdaptiveMap.with_profile(p)")
val result = collection_origin_remap_v1(deleted, [deleted, survivor], [survivor])
expect(collection_origin_remap_kind(result)).to_equal("lost")
```

</details>

### operation accounting oracle

#### counts membership hits and misses without changing cardinality

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
var c = collection_counts_new()
c = cc_counts_after(c, CollectionSemanticOp.Contains, CollectionOpOutcome.Hit)
c = cc_counts_after(c, CollectionSemanticOp.Contains, CollectionOpOutcome.Miss)
expect(c.lookup_hit).to_equal(1)  # oracle: one Contains call with a Hit outcome was recorded
expect(c.lookup_miss).to_equal(1)  # oracle: one Contains call with a Miss outcome was recorded
expect(c.cardinality).to_equal(0)  # oracle: membership tests never add or remove a key, so cardinality stays at its initial 0
```

</details>

#### does not count a duplicate insert as a new key

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var c = collection_counts_new()
c = cc_counts_after(c, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.NewKey)
c = cc_counts_after(c, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.Present)
expect(c.insert_attempt).to_equal(2)  # oracle: both insert calls count as attempts, the new key and the duplicate
expect(c.insert_new_key).to_equal(1)  # oracle: only the first insert created a key
expect(c.cardinality).to_equal(1)  # oracle: the duplicate insert must not grow the collection, so one key remains
```

</details>

#### does not decrement cardinality on a failed erase

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var c = collection_counts_new()
c = cc_counts_after(c, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey)
c = cc_counts_after(c, CollectionSemanticOp.Erase, CollectionOpOutcome.Absent)
expect(c.erase_attempt).to_equal(1)  # oracle: one erase call was attempted
expect(c.erase_existing_key).to_equal(0)  # oracle: the erased key was absent, so no existing key was removed
expect(c.cardinality).to_equal(1)  # oracle: the failed erase must not decrement the one inserted key
```

</details>

#### counts a value replacement without changing cardinality

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var c = collection_counts_new()
c = cc_counts_after(c, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey)
c = cc_counts_after(c, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.Replaced)
expect(c.replace_value).to_equal(1)  # oracle: the second insert replaced the value of an existing key
expect(c.insert_new_key).to_equal(1)  # oracle: only the first insert created a key
expect(c.cardinality).to_equal(1)  # oracle: a replacement keeps the one existing key
```

</details>

#### records a resize reinsert as maintenance, not as user insertions

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var c = collection_counts_new()
c = cc_counts_after(c, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey)
c = cc_counts_after(c, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey)
val resized = collection_counts_record_maintenance(c, 2) ?? panic("maintenance rejected")
expect(resized.maintenance_events).to_equal(1)  # oracle: one resize event was recorded as maintenance
expect(resized.maintenance_reinserted).to_equal(2)  # oracle: the resize reinserted both stored keys
expect(resized.insert_attempt).to_equal(2)  # oracle: reinserts are maintenance, so only the two user inserts count as attempts
expect(resized.insert_new_key).to_equal(2)  # oracle: both user inserts created a new key
expect(resized.cardinality).to_equal(2)  # oracle: two distinct keys remain after the resize
```

</details>

#### rejects a maintenance reinsert larger than the collection

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(collection_counts_record_maintenance(collection_counts_new(), 1).?).to_equal(false)
```

</details>

#### rejects an outcome that the operation cannot produce

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = collection_counts_record(collection_counts_new(),
    CollectionSemanticOp.Erase, CollectionOpOutcome.NewKey)
expect(result.is_err()).to_equal(true)
```

</details>

#### rejects a successful erase from an empty collection

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = collection_counts_record(collection_counts_new(),
    CollectionSemanticOp.Erase, CollectionOpOutcome.Removed)
expect(result.is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 35 |
| Active scenarios | 35 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-002`
- `REQ-PSC-003`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `838841b9bc9a8811ccb7ee40aea6ca811c88b017525cb584e949ccfce0a3d244`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `838841b9bc9a8811ccb7ee40aea6ca811c88b017525cb584e949ccfce0a3d244`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `838841b9bc9a8811ccb7ee40aea6ca811c88b017525cb584e949ccfce0a3d244`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/semantics/collection_origin_identity_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/collection_origin_identity_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=60 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/semantics/collection_origin_identity_spec.spl:72:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'describes adaptive maps as key-sorted maps that report insert outcomes' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/semantics/collection_origin_identity_spec.spl:80:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'marks builtin Dict iteration order as backend dependent' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/semantics/collection_origin_identity_spec.spl:86:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'says generic Map reports erase but not insert outcomes' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/semantics/collection_origin_identity_spec.spl:91:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'has no contract for an unknown or same-named user type' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/compiler/semantics/collection_origin_identity_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
