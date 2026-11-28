# perf_facts_collection_contracts_spec

> Executable specification of the collection semantic contracts, operation

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 15 | 15 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_facts_collection_contracts_spec

Executable specification of the collection semantic contracts, operation

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_facts_collection_contracts_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the collection semantic contracts, operation
identities, creation origins and the operation-accounting oracle in
`perf_facts/collection_contracts.spl`, for the owners of adaptive-collection
planning. These records describe meaning only; they never authorize a rewrite,
so every unknown type, method, site or outcome must be refused rather than
guessed.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_facts_collection_contracts_spec.spl`.
Scenarios are grouped by the four record families: contracts, operation ids,
origins (identity and remap) and the counting oracle.

## Compatibility and limitations
Site ids are built with the real `collection_feedback` helpers, so the origin
scenarios pin the binding between that module and this one. Type names are the
canonical defining-module strings exported by the module.

## Verification guidance and troubleshooting
A contract failure means a documented ordering or key guarantee changed. An
origin failure means identity stopped surviving whitespace or comment edits or
started surviving a real change. A counting failure names the operation and
outcome pair whose cardinality arithmetic moved.

## Scenarios

### collection semantic contracts

#### pins order, key and outcome reporting for every known collection type

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Look up the contract of each of the six canonical type names
   - Expected: adaptive_map.family equals `CollectionFamily.Map`
   - Expected: adaptive_map.order equals `CollectionIterationOrder.KeySortedElseInsertion)  # oracle: sorted while keys... (full value in folded executable source)`
   - Expected: adaptive_map.key_contract equals `CollectionKeyContract.HashEqOrd`
   - Expected: adaptive_set.family equals `CollectionFamily.Set`
   - Expected: adaptive_set.order equals `CollectionIterationOrder.KeySortedElseInsertion`
   - Expected: text_map.order equals `CollectionIterationOrder.KeySorted)  # oracle: text keys always have a native... (full value in folded executable source)`
   - Expected: text_map.key_contract equals `CollectionKeyContract.TextKey`
   - Expected: text_set.family equals `CollectionFamily.Set`
   - Expected: text_set.order equals `CollectionIterationOrder.KeySorted`
   - Expected: generic.order equals `CollectionIterationOrder.Unspecified)  # oracle: bucket order may change afte... (full value in folded executable source)`
   - Expected: generic.reports_insert_outcome is false
   - Expected: generic.reports_erase_outcome is true
   - Expected: builtin.order equals `CollectionIterationOrder.BackendDependent)  # oracle: interpreter sorts keys,... (full value in folded executable source)`
   - Expected: builtin.key_contract equals `CollectionKeyContract.RuntimeKey`
   - Expected: builtin.reports_erase_outcome is false
- Look up a name that is not a known collection
   - Expected: collection_semantic_contract_v1("user.Map").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Look up the contract of each of the six canonical type names")
val adaptive_map = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_MAP).unwrap()
expect(adaptive_map.family).to_equal(CollectionFamily.Map)
expect(adaptive_map.order).to_equal(CollectionIterationOrder.KeySortedElseInsertion)  # oracle: sorted while keys have native order, insertion otherwise
expect(adaptive_map.key_contract).to_equal(CollectionKeyContract.HashEqOrd)
val adaptive_set = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_SET).unwrap()
expect(adaptive_set.family).to_equal(CollectionFamily.Set)
expect(adaptive_set.order).to_equal(CollectionIterationOrder.KeySortedElseInsertion)
val text_map = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_MAP).unwrap()
expect(text_map.order).to_equal(CollectionIterationOrder.KeySorted)  # oracle: text keys always have a native order
expect(text_map.key_contract).to_equal(CollectionKeyContract.TextKey)
val text_set = collection_semantic_contract_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_SET).unwrap()
expect(text_set.family).to_equal(CollectionFamily.Set)
expect(text_set.order).to_equal(CollectionIterationOrder.KeySorted)
val generic = collection_semantic_contract_v1(COLLECTION_TYPE_GENERIC_MAP).unwrap()
expect(generic.order).to_equal(CollectionIterationOrder.Unspecified)  # oracle: bucket order may change after a resize
expect(generic.reports_insert_outcome).to_equal(false)  # oracle: Map.insert does not say whether the key was new
expect(generic.reports_erase_outcome).to_equal(true)
val builtin = collection_semantic_contract_v1(COLLECTION_TYPE_BUILTIN_DICT).unwrap()
expect(builtin.order).to_equal(CollectionIterationOrder.BackendDependent)  # oracle: interpreter sorts keys, native uses slot order
expect(builtin.key_contract).to_equal(CollectionKeyContract.RuntimeKey)
expect(builtin.reports_erase_outcome).to_equal(false)
step("Look up a name that is not a known collection")
expect(collection_semantic_contract_v1("user.Map").?).to_equal(false)  # oracle: a same-named user type must not match a stdlib contract
```

</details>

### collection semantic operation identities

#### maps methods of every type to their operation and leaves the rest unmapped

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Map the adaptive map and text map surface
   - Expected: cc_op_name(type_name, "get") equals `lookup`
   - Expected: cc_op_name(type_name, "contains_key") equals `contains`
   - Expected: cc_op_name(type_name, "put") equals `insert_or_replace`
   - Expected: cc_op_name(type_name, "remove") equals `erase`
   - Expected: cc_op_name(type_name, "clear") equals `clear`
   - Expected: cc_op_name(type_name, "len") equals `len`
   - Expected: cc_op_name(type_name, "keys") equals `iterate`
   - Expected: cc_op_name(type_name, "entries") equals `iterate`
   - Expected: cc_op_name(type_name, "rehash") equals `"unmapped")  # oracle: maintenance is not a user operation`
- Map the set surface
   - Expected: cc_op_name(type_name, "contains") equals `contains`
   - Expected: cc_op_name(type_name, "insert") equals `insert_if_absent`
   - Expected: cc_op_name(type_name, "remove") equals `erase`
   - Expected: cc_op_name(type_name, "clear") equals `clear`
   - Expected: cc_op_name(type_name, "len") equals `len`
   - Expected: cc_op_name(type_name, "snapshot_values") equals `iterate`
   - Expected: cc_op_name(type_name, "storage_get") equals `"unmapped")  # oracle: unmeasured internal readers stay unmapped`
- Map the generic map surface
   - Expected: cc_op_name(generic, "get") equals `lookup`
   - Expected: cc_op_name(generic, "get_or_default") equals `lookup`
   - Expected: cc_op_name(generic, "has") equals `contains`
   - Expected: cc_op_name(generic, "insert") equals `insert_or_replace`
   - Expected: cc_op_name(generic, "insert_if_absent") equals `insert_if_absent`
   - Expected: cc_op_name(generic, "remove") equals `erase`
   - Expected: cc_op_name(generic, "clear") equals `clear`
   - Expected: cc_op_name(generic, "len") equals `len`
   - Expected: cc_op_name(generic, "is_empty") equals `len`
   - Expected: cc_op_name(generic, method) equals `iterate`
   - Expected: cc_op_name(generic, "rehash") equals `"unmapped")  # oracle: rehash is maintenance`
- Map the builtin dictionary surface
   - Expected: cc_op_name(dict, method) equals `lookup`
   - Expected: cc_op_name(dict, method) equals `contains`
   - Expected: cc_op_name(dict, method) equals `insert_or_replace`
   - Expected: cc_op_name(dict, "setdefault") equals `insert_if_absent`
   - Expected: cc_op_name(dict, "remove") equals `erase`
   - Expected: cc_op_name(dict, "delete") equals `erase`
   - Expected: cc_op_name(dict, "clear") equals `clear`
   - Expected: cc_op_name(dict, method) equals `len`
   - Expected: cc_op_name(dict, method) equals `iterate`
   - Expected: cc_op_name(dict, "merge") equals `"unmapped")  # oracle: compound bulk edits fail closed`
- Ask about a type that is not a collection
   - Expected: cc_op_name("user.Map", "get") equals `"unmapped")  # oracle: no contract, no operation identity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Map the adaptive map and text map surface")
for type_name in [COLLECTION_TYPE_ADAPTIVE_MAP, COLLECTION_TYPE_ADAPTIVE_TEXT_MAP]:
    expect(cc_op_name(type_name, "get")).to_equal("lookup")
    expect(cc_op_name(type_name, "contains_key")).to_equal("contains")
    expect(cc_op_name(type_name, "put")).to_equal("insert_or_replace")
    expect(cc_op_name(type_name, "remove")).to_equal("erase")
    expect(cc_op_name(type_name, "clear")).to_equal("clear")
    expect(cc_op_name(type_name, "len")).to_equal("len")
    expect(cc_op_name(type_name, "keys")).to_equal("iterate")
    expect(cc_op_name(type_name, "entries")).to_equal("iterate")
    expect(cc_op_name(type_name, "rehash")).to_equal("unmapped")  # oracle: maintenance is not a user operation
step("Map the set surface")
for type_name in [COLLECTION_TYPE_ADAPTIVE_SET, COLLECTION_TYPE_ADAPTIVE_TEXT_SET]:
    expect(cc_op_name(type_name, "contains")).to_equal("contains")
    expect(cc_op_name(type_name, "insert")).to_equal("insert_if_absent")
    expect(cc_op_name(type_name, "remove")).to_equal("erase")
    expect(cc_op_name(type_name, "clear")).to_equal("clear")
    expect(cc_op_name(type_name, "len")).to_equal("len")
    expect(cc_op_name(type_name, "snapshot_values")).to_equal("iterate")
    expect(cc_op_name(type_name, "storage_get")).to_equal("unmapped")  # oracle: unmeasured internal readers stay unmapped
step("Map the generic map surface")
val generic = COLLECTION_TYPE_GENERIC_MAP
expect(cc_op_name(generic, "get")).to_equal("lookup")
expect(cc_op_name(generic, "get_or_default")).to_equal("lookup")
expect(cc_op_name(generic, "has")).to_equal("contains")
expect(cc_op_name(generic, "insert")).to_equal("insert_or_replace")
expect(cc_op_name(generic, "insert_if_absent")).to_equal("insert_if_absent")
expect(cc_op_name(generic, "remove")).to_equal("erase")
expect(cc_op_name(generic, "clear")).to_equal("clear")
expect(cc_op_name(generic, "len")).to_equal("len")
expect(cc_op_name(generic, "is_empty")).to_equal("len")
for method in ["keys", "values", "entries", "for_each"]:
    expect(cc_op_name(generic, method)).to_equal("iterate")
expect(cc_op_name(generic, "rehash")).to_equal("unmapped")  # oracle: rehash is maintenance
step("Map the builtin dictionary surface")
val dict = COLLECTION_TYPE_BUILTIN_DICT
for method in ["get", "get_or", "index_get"]:
    expect(cc_op_name(dict, method)).to_equal("lookup")
for method in ["has", "contains", "contains_key"]:
    expect(cc_op_name(dict, method)).to_equal("contains")
for method in ["set", "insert", "index_set"]:
    expect(cc_op_name(dict, method)).to_equal("insert_or_replace")
expect(cc_op_name(dict, "setdefault")).to_equal("insert_if_absent")
expect(cc_op_name(dict, "remove")).to_equal("erase")
expect(cc_op_name(dict, "delete")).to_equal("erase")
expect(cc_op_name(dict, "clear")).to_equal("clear")
for method in ["len", "length", "is_empty"]:
    expect(cc_op_name(dict, method)).to_equal("len")
for method in ["keys", "values", "entries", "items", "for_each", "each"]:
    expect(cc_op_name(dict, method)).to_equal("iterate")
expect(cc_op_name(dict, "merge")).to_equal("unmapped")  # oracle: compound bulk edits fail closed
step("Ask about a type that is not a collection")
expect(cc_op_name("user.Map", "get")).to_equal("unmapped")  # oracle: no contract, no operation identity
```

</details>

### collection creation origins

#### fingerprints declarations by token, not by spacing or line breaks

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fingerprint one declaration written three ways
   - Expected: tight equals `loose)  # oracle: spacing does not change the token stream`
   - Expected: tight == edited is false
- Fingerprint the empty declaration


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Fingerprint one declaration written three ways")
val tight = collection_declaration_token_fingerprint("val m = {}")
val loose = collection_declaration_token_fingerprint("val   m   =   {}")
val edited = collection_declaration_token_fingerprint("val m = {1: 2}")
expect(tight).to_equal(loose)  # oracle: spacing does not change the token stream
expect(tight == edited).to_equal(false)  # oracle: a different initializer is a different declaration
expect(tight).to_start_with("tok-v1-fnv64:")
step("Fingerprint the empty declaration")
expect(collection_declaration_token_fingerprint("")).to_start_with("tok-v1-fnv64:")  # oracle: an empty stream still reaches end-of-file
```

</details>

#### ignores spaces in type arguments but not their identity

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fingerprint one specialization with and without whitespace
   - Expected: compact equals `spaced)  # oracle: spaces and tabs inside an argument are stripped`
   - Expected: compact == collection_type_fingerprint_v1("Map", ["i64", "text"]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Fingerprint one specialization with and without whitespace")
val compact = collection_type_fingerprint_v1("Map", ["text", "i64"])
val spaced = collection_type_fingerprint_v1("Map", ["te xt", "i\t64"])
expect(compact).to_equal(spaced)  # oracle: spaces and tabs inside an argument are stripped
expect(compact == collection_type_fingerprint_v1("Map", ["i64", "text"])).to_equal(false)  # oracle: argument order is part of identity
expect(compact).to_start_with("ctype-fnv64:")
```

</details>

#### builds an origin from a site that matches its declaration and refuses any other

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build an origin from the real collection_feedback site id
   - Expected: origin.legacy_site_id equals `site`
- Build the same origin from a reformatted declaration
   - Expected: again.origin_id equals `origin.origin_id)  # oracle: spacing changes neither the site hash nor the to... (full value in folded executable source)`
- Refuse a missing binding, a missing type fingerprint, a foreign site and a foreign declaration
   - Expected: collection_origin_v1(site, "mod/a", "", "", CollectionCreationKind.Local, declaration, "ctype-x").is_err() is true
   - Expected: collection_origin_v1(site, "mod/a", "", "items", CollectionCreationKind.Local, declaration, "").is_err() is true
   - Expected: collection_origin_v1(site, "mod/b", "", "items", CollectionCreationKind.Local, declaration, "ctype-x").is_err() is true
   - Expected: collection_origin_v1(site, "mod/a", "", "items", CollectionCreationKind.Local, "val items = {1: 1}", "ctype-x").is_err() is true
- Build a field origin whose site id carries a parse-order ordinal
   - Expected: field.creation_kind equals `CollectionCreationKind.Field)  # oracle: the ordinal suffix is dropped before... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Build an origin from the real collection_feedback site id")
val declaration = "val items = {}"
val site = cc_site("mod/a", "", "items", false, declaration)
val origin = collection_origin_v1(site, "mod/a", "", "items", CollectionCreationKind.Local, declaration, "ctype-x").unwrap()
expect(origin.origin_id).to_start_with("corigin-v1:")
expect(origin.legacy_site_id).to_equal(site)
step("Build the same origin from a reformatted declaration")
val reformatted = "val   items   =   {}"
val again = collection_origin_v1(cc_site("mod/a", "", "items", false, reformatted), "mod/a", "", "items",
    CollectionCreationKind.Local, reformatted, "ctype-x").unwrap()
expect(again.origin_id).to_equal(origin.origin_id)  # oracle: spacing changes neither the site hash nor the token fingerprint
step("Refuse a missing binding, a missing type fingerprint, a foreign site and a foreign declaration")
expect(collection_origin_v1(site, "mod/a", "", "", CollectionCreationKind.Local, declaration, "ctype-x").is_err()).to_equal(true)  # oracle: an origin needs a binding name
expect(collection_origin_v1(site, "mod/a", "", "items", CollectionCreationKind.Local, declaration, "").is_err()).to_equal(true)  # oracle: an origin needs a type fingerprint
expect(collection_origin_v1(site, "mod/b", "", "items", CollectionCreationKind.Local, declaration, "ctype-x").is_err()).to_equal(true)  # oracle: a site from another module is not this binding's
expect(collection_origin_v1(site, "mod/a", "", "items", CollectionCreationKind.Local, "val items = {1: 1}", "ctype-x").is_err()).to_equal(true)  # oracle: the site hash was not computed from this declaration
step("Build a field origin whose site id carries a parse-order ordinal")
val field_site = cc_site("mod/a", "Owner", "table", true, declaration) + ":2"
val field = collection_origin_v1(field_site, "mod/a", "Owner", "table", CollectionCreationKind.Field, declaration, "ctype-x").unwrap()
expect(field.creation_kind).to_equal(CollectionCreationKind.Field)  # oracle: the ordinal suffix is dropped before comparing hashes
```

</details>

#### keys a labelled site by its label alone

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build labelled origins from two different declarations
   - Expected: first.origin_id equals `second.origin_id)  # oracle: a user label survives any edit of the declaration`
   - Expected: first.token_fingerprint == second.token_fingerprint is false
- Refuse a label with a space
   - Expected: collection_origin_v1("ast://mod/a/label/bad label", "mod/a", "", "t", CollectionCreationKind.Local, "val t = {}", "ctype-x").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Build labelled origins from two different declarations")
val label_site = "ast://mod/a/label/hot-table"
val first = collection_origin_v1(label_site, "mod/a", "", "t", CollectionCreationKind.Local, "val t = {}", "ctype-x").unwrap()
val second = collection_origin_v1(label_site, "mod/a", "", "t", CollectionCreationKind.Local, "val t = {1: 2}", "ctype-x").unwrap()
expect(first.origin_id).to_equal(second.origin_id)  # oracle: a user label survives any edit of the declaration
expect(first.origin_id).to_start_with("corigin-v1:label:")
expect(first.token_fingerprint == second.token_fingerprint).to_equal(false)  # oracle: the token fingerprint still records the edit
step("Refuse a label with a space")
expect(collection_origin_v1("ast://mod/a/label/bad label", "mod/a", "", "t", CollectionCreationKind.Local, "val t = {}", "ctype-x").is_err()).to_equal(true)  # oracle: labels are word characters, dots and dashes only
```

</details>

#### numbers repeated origin ids in parse order

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Number two identical origins and one distinct origin
   - Expected: numbered.len() equals `3)  # oracle: three origins in, three out`
   - Expected: numbered[0].origin_id equals `a.origin_id)  # oracle: the first occurrence keeps the bare id`
   - Expected: numbered[1].origin_id equals `b.origin_id)  # oracle: a distinct origin is untouched`
   - Expected: numbered[2].origin_id equals `a.origin_id + ":1")  # oracle: the second occurrence of one id gets ordinal 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Number two identical origins and one distinct origin")
val a = cc_origin("mod/a", "", "items", "val items = {}", "ctype-x")
val b = cc_origin("mod/a", "", "other", "val other = {}", "ctype-x")
val numbered = collection_origins_v1_number([a, b, a])
expect(numbered.len()).to_equal(3)  # oracle: three origins in, three out
expect(numbered[0].origin_id).to_equal(a.origin_id)  # oracle: the first occurrence keeps the bare id
expect(numbered[1].origin_id).to_equal(b.origin_id)  # oracle: a distinct origin is untouched
expect(numbered[2].origin_id).to_equal(a.origin_id + ":1")  # oracle: the second occurrence of one id gets ordinal 1
```

</details>

### collection origin remapping

#### classifies a previous origin as exact, remapped, ambiguous or lost

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Remap an origin that is still present unchanged
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old, sibling], [old, sibling])) equals `exact`
- Remap an origin whose declaration text changed but whose binding and type did not
   - Expected: collection_origin_remap_kind(remapped) equals `remapped`
   - Expected: old_id equals `old.origin_id`
   - Expected: new_id equals `edited.origin_id`
- Remap when two current origins match equally well
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [edited, twin])) equals `"ambiguous")  # oracle: two edited candidates cannot be told apart`
- Remap when the current list holds the exact id twice
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [old, old])) equals `"ambiguous")  # oracle: a duplicated exact id is ambiguous rather than exact`
- Remap when the declaration was deleted or retyped
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [sibling])) equals `"lost")  # oracle: no current origin shares the binding`
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [retyped])) equals `"lost")  # oracle: a different type fingerprint is a different collection`
- Check that a surviving sibling's exact id is never taken over
   - Expected: collection_origin_remap_kind(claimed) equals `"lost")  # oracle: the edited origin exactly keeps its own previous id, so it... (full value in folded executable source)`
- Check every remap constructor renders its own kind
   - Expected: collection_origin_remap_kind(CollectionOriginRemapV1.Ambiguous(old_id: "a", candidates: [])) equals `ambiguous`
   - Expected: collection_origin_remap_kind(CollectionOriginRemapV1.Lost(old_id: "a")) equals `lost`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Remap an origin that is still present unchanged")
val old = cc_origin("mod/a", "", "items", "val items = {}", "ctype-x")
val sibling = cc_origin("mod/a", "", "other", "val other = {}", "ctype-x")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old, sibling], [old, sibling]))).to_equal("exact")
step("Remap an origin whose declaration text changed but whose binding and type did not")
val edited = cc_origin("mod/a", "", "items", "val items = {1: 2}", "ctype-x")
val remapped = collection_origin_remap_v1(old, [old, sibling], [edited, sibling])
expect(collection_origin_remap_kind(remapped)).to_equal("remapped")
match remapped:
    case CollectionOriginRemapV1.Remapped(old_id, new_id):
        expect(old_id).to_equal(old.origin_id)
        expect(new_id).to_equal(edited.origin_id)
    case _: expect(false).to_equal(true)
step("Remap when two current origins match equally well")
val twin = cc_origin("mod/a", "", "items", "val items = {3: 4}", "ctype-x")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [edited, twin]))).to_equal("ambiguous")  # oracle: two edited candidates cannot be told apart
step("Remap when the current list holds the exact id twice")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [old, old]))).to_equal("ambiguous")  # oracle: a duplicated exact id is ambiguous rather than exact
step("Remap when the declaration was deleted or retyped")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [sibling]))).to_equal("lost")  # oracle: no current origin shares the binding
val retyped = cc_origin("mod/a", "", "items", "val items = {1: 2}", "ctype-y")
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [retyped]))).to_equal("lost")  # oracle: a different type fingerprint is a different collection
step("Check that a surviving sibling's exact id is never taken over")
val claimed = collection_origin_remap_v1(old, [old, edited], [edited])
expect(collection_origin_remap_kind(claimed)).to_equal("lost")  # oracle: the edited origin exactly keeps its own previous id, so it is not the successor of old
step("Check every remap constructor renders its own kind")
expect(collection_origin_remap_kind(CollectionOriginRemapV1.Ambiguous(old_id: "a", candidates: []))).to_equal("ambiguous")
expect(collection_origin_remap_kind(CollectionOriginRemapV1.Lost(old_id: "a"))).to_equal("lost")
```

</details>

### collection operation accounting

#### counts lookups and contains by hit and miss

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Record two hits and two misses across Lookup and Contains
   - Expected: counts.lookup_hit equals `2)  # oracle: one Lookup hit plus one Contains hit`
   - Expected: counts.lookup_miss equals `2)  # oracle: one Lookup miss plus one Contains miss`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Record two hits and two misses across Lookup and Contains")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.Lookup, CollectionOpOutcome.Hit).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Lookup, CollectionOpOutcome.Miss).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Contains, CollectionOpOutcome.Hit).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Contains, CollectionOpOutcome.Miss).unwrap()
expect(counts.lookup_hit).to_equal(2)  # oracle: one Lookup hit plus one Contains hit
expect(counts.lookup_miss).to_equal(2)  # oracle: one Lookup miss plus one Contains miss
expect(cc_err(collection_counts_record(counts, CollectionSemanticOp.Lookup, CollectionOpOutcome.NewKey))).to_contain("cannot produce outcome")  # oracle: a lookup cannot insert a key
```

</details>

#### moves cardinality only on committed insertions and erasures

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Insert two new keys, replace one value, and attempt a duplicate insert-if-absent
   - Expected: counts.insert_attempt equals `4)  # oracle: four insert calls were made`
   - Expected: counts.insert_new_key equals `2)  # oracle: two of them added keys`
   - Expected: counts.replace_value equals `1)  # oracle: exactly one replaced a value`
   - Expected: counts.cardinality equals `2)  # oracle: replace and present change nothing`
- Erase one existing key and one absent key
   - Expected: counts.erase_attempt equals `2)  # oracle: one Removed plus one Absent attempt`
   - Expected: counts.erase_existing_key equals `1)  # oracle: only the Removed attempt hit a key`
   - Expected: counts.cardinality equals `1)  # oracle: two keys minus one removal`
- Observe len, iterate and clear
   - Expected: counts.scan_start equals `1)  # oracle: only Iterate starts a scan, Len does not`
   - Expected: counts.cardinality equals `1)  # oracle: two keys minus one removal`
   - Expected: counts.clear_count equals `1)  # oracle: one clear call`
   - Expected: counts.cardinality equals `0)  # oracle: clear empties the collection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Insert two new keys, replace one value, and attempt a duplicate insert-if-absent")
var counts = collection_counts_new()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.NewKey).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.Replaced).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.Present).unwrap()
expect(counts.insert_attempt).to_equal(4)  # oracle: four insert calls were made
expect(counts.insert_new_key).to_equal(2)  # oracle: two of them added keys
expect(counts.replace_value).to_equal(1)  # oracle: exactly one replaced a value
expect(counts.cardinality).to_equal(2)  # oracle: replace and present change nothing
step("Erase one existing key and one absent key")
counts = collection_counts_record(counts, CollectionSemanticOp.Erase, CollectionOpOutcome.Removed).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Erase, CollectionOpOutcome.Absent).unwrap()
expect(counts.erase_attempt).to_equal(2)  # oracle: one Removed plus one Absent attempt
expect(counts.erase_existing_key).to_equal(1)  # oracle: only the Removed attempt hit a key
expect(counts.cardinality).to_equal(1)  # oracle: two keys minus one removal
step("Observe len, iterate and clear")
counts = collection_counts_record(counts, CollectionSemanticOp.Len, CollectionOpOutcome.Done).unwrap()
counts = collection_counts_record(counts, CollectionSemanticOp.Iterate, CollectionOpOutcome.Done).unwrap()
expect(counts.scan_start).to_equal(1)  # oracle: only Iterate starts a scan, Len does not
expect(counts.cardinality).to_equal(1)  # oracle: two keys minus one removal
counts = collection_counts_record(counts, CollectionSemanticOp.Clear, CollectionOpOutcome.Done).unwrap()
expect(counts.clear_count).to_equal(1)  # oracle: one clear call
expect(counts.cardinality).to_equal(0)  # oracle: clear empties the collection
```

</details>

#### refuses outcomes that an operation cannot produce

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed each operation an outcome it can never report
- Erase a key from an empty collection


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Feed each operation an outcome it can never report")
val empty = collection_counts_new()
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.Removed))).to_contain("insert_or_replace")  # oracle: an insert cannot remove
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.InsertIfAbsent, CollectionOpOutcome.Replaced))).to_contain("insert_if_absent")  # oracle: insert-if-absent never replaces
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.Erase, CollectionOpOutcome.Hit))).to_contain("erase")  # oracle: an erase reports removed or absent only
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.Clear, CollectionOpOutcome.Hit))).to_contain("clear")  # oracle: clear reports done only
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.Len, CollectionOpOutcome.Hit))).to_contain("len")  # oracle: len reports done only
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.Iterate, CollectionOpOutcome.Hit))).to_contain("iterate")  # oracle: iterate reports done only
step("Erase a key from an empty collection")
expect(cc_err(collection_counts_record(empty, CollectionSemanticOp.Erase, CollectionOpOutcome.Removed))).to_contain("empty collection")  # oracle: nothing can be removed from cardinality zero
```

</details>

#### counts maintenance separately and bounds reinsertions by cardinality

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Insert three keys and record a rebuild that reinserts all three
   - Expected: rebuilt.maintenance_events equals `1)  # oracle: one rebuild recorded`
   - Expected: rebuilt.maintenance_reinserted equals `3)  # oracle: the rebuild reinserted all three stored keys`
   - Expected: rebuilt.insert_attempt equals `3)  # oracle: maintenance is not a user insertion`
- Record rebuilds that reinsert more than exist or a negative number
   - Expected: collection_counts_record_maintenance(counts, 4).? is false
   - Expected: collection_counts_record_maintenance(counts, -1).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Insert three keys and record a rebuild that reinserts all three")
var counts = collection_counts_new()
var added = 0
while added < 3:
    counts = collection_counts_record(counts, CollectionSemanticOp.InsertOrReplace, CollectionOpOutcome.NewKey).unwrap()
    added = added + 1
val rebuilt = collection_counts_record_maintenance(counts, 3).unwrap()
expect(rebuilt.maintenance_events).to_equal(1)  # oracle: one rebuild recorded
expect(rebuilt.maintenance_reinserted).to_equal(3)  # oracle: the rebuild reinserted all three stored keys
expect(rebuilt.insert_attempt).to_equal(3)  # oracle: maintenance is not a user insertion
step("Record rebuilds that reinsert more than exist or a negative number")
expect(collection_counts_record_maintenance(counts, 4).?).to_equal(false)  # oracle: four reinsertions exceed the three stored keys
expect(collection_counts_record_maintenance(counts, -1).?).to_equal(false)  # oracle: a negative count is impossible
```

</details>

### collection origin remapping across scopes

#### never remaps an origin onto a different module, owner or creation kind

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Remap against current origins that share binding and type but live elsewhere
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_module])) equals `"lost")  # oracle: a different module is a different collection`
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_owner])) equals `"lost")  # oracle: a different owner path is a different collection`
   - Expected: collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_kind])) equals `"lost")  # oracle: a field is not the successor of a local`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Remap against current origins that share binding and type but live elsewhere")
val old = cc_origin("mod/a", "", "items", "val items = {}", "ctype-x")
val other_module = cc_origin("mod/b", "", "items", "val items = {1: 2}", "ctype-x")
val other_owner = cc_origin("mod/a", "Owner", "items", "val items = {1: 2}", "ctype-x")
val field_declaration = "val items = {1: 2}"
val field_site = cc_site("mod/a", "", "items", true, field_declaration)
val other_kind = collection_origin_v1(field_site, "mod/a", "", "items", CollectionCreationKind.Field, field_declaration, "ctype-x").unwrap()
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_module]))).to_equal("lost")  # oracle: a different module is a different collection
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_owner]))).to_equal("lost")  # oracle: a different owner path is a different collection
expect(collection_origin_remap_kind(collection_origin_remap_v1(old, [old], [other_kind]))).to_equal("lost")  # oracle: a field is not the successor of a local
```

</details>

#### fingerprints a multi-line declaration by its tokens and ignores the line breaks

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fingerprint a declaration with a trailing line break and the same declaration without
   - Expected: split equals `joined)  # oracle: a trailing line break is dropped from the token stream`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Fingerprint a declaration with a trailing line break and the same declaration without")
val split = collection_declaration_token_fingerprint("val m =\n    {}")
val joined = collection_declaration_token_fingerprint("val m = {}")
expect(split).to_equal(joined)  # oracle: a trailing line break is dropped from the token stream
expect(split).to_start_with("tok-v1-fnv64:")
```

</details>

### token fingerprints and block structure

#### separates block structure and leading indentation from spacing and line breaks

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fingerprint two statements on separate lines and on one line
   - Expected: two_lines equals `one_line)  # oracle: Newline tokens are not recorded, so the line break betwe... (full value in folded executable source)`
- Fingerprint a block-bodied declaration and an inline one
   - Expected: block == inline is false
- Fingerprint the same block at two indent depths and with leading indentation
   - Expected: block equals `deeper)  # oracle: indent depth does not count, only the structure`
   - Expected: leading == collection_declaration_token_fingerprint("val a = 1") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Fingerprint two statements on separate lines and on one line")
val two_lines = collection_declaration_token_fingerprint("val a = 1\nval b = 2")
val one_line = collection_declaration_token_fingerprint("val a = 1 val b = 2")
expect(two_lines).to_equal(one_line)  # oracle: Newline tokens are not recorded, so the line break between statements is not part of identity
step("Fingerprint a block-bodied declaration and an inline one")
val block = collection_declaration_token_fingerprint("fn f():\n    1")
val inline = collection_declaration_token_fingerprint("fn f(): 1")
expect(block == inline).to_equal(false)  # oracle: the block form emits Indent and Dedent tokens that the inline form lacks
step("Fingerprint the same block at two indent depths and with leading indentation")
val deeper = collection_declaration_token_fingerprint("fn f():\n        1")
expect(block).to_equal(deeper)  # oracle: indent depth does not count, only the structure
val leading = collection_declaration_token_fingerprint("    val a = 1")
expect(leading == collection_declaration_token_fingerprint("val a = 1")).to_equal(false)  # oracle: leading indentation counts
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 15 |
| Active scenarios | 15 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `476f5dc8eabfa60923e03cadd1444daa9e794aec9c2a84483cccc40033e7ccae`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `476f5dc8eabfa60923e03cadd1444daa9e794aec9c2a84483cccc40033e7ccae`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `476f5dc8eabfa60923e03cadd1444daa9e794aec9c2a84483cccc40033e7ccae`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_facts_collection_contracts_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_facts_collection_contracts_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_facts_collection_contracts_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_facts_collection_contracts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
