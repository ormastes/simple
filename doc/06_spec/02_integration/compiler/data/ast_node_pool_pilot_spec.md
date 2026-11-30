# ast_node_pool_pilot_spec

> The AST node-pool pilot exposes the binary-expression family of the existing

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_node_pool_pilot_spec

The AST node-pool pilot exposes the binary-expression family of the existing

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/ast_node_pool_pilot_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The AST node-pool pilot exposes the binary-expression family of the existing
compiler AST pool through a generated `@node_tree` view. The storage mechanism
of each attribute (`direct` owner accessor, `column` array indexed by node id,
`sparse_hash` side table) is selected by a source tag (`@attr_storage("...")`
on the `@node_tree` class or on a field) or by an SDN `data_policy.rules` row,
both merged by the W1 resolver; the committed pilot reads `source_span` and
`left` directly, `op` through a column and `inferred_type: text?` through a
sparse hash store. Readers are compiler authors adopting typed node views and
the storage owners comparing layouts.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
(W3, sections 3.1, 6.2, 8.4, 12.3, 14.3 item 2; ATTR-25, ATTR-26). Category: Language.
## Operator workflow
bin/simple test test/02_integration/compiler/data/ast_node_pool_pilot_spec.spl
Regenerate the view: bin/simple run src/app/compiler_schema/main.spl node_views
## Compatibility and limitations
Read and access half only: no `NotInit` builder (W2c) and no native layout
lowering. The generated column and hash stores are keyed by node id and filled
by their owner; the pilot's reference adapters are for parity, not production
storage. A `column` attribute must not be `Option<T>` (use `sparse_hash`).
## Verification guidance and troubleshooting
A RED on the freshness scenario means the committed generated view differs
from a fresh generation: regenerate it, never hand-edit it.

## Scenarios

### AST node pool pilot

#### returns the same source span through direct, column and sparse-hash storage

- Build two binary expressions in the compiler AST pool
- Fill the reference column and hash-row stores, and the generated op column, from the same attribute values
   - Expected: op_column.set(inputs.nodes[i], inputs.ops[i]).is_ok() is true
- Verify the generated view over the pool, the columns and the rows all return the built values
   - Exec capture: after_step
   - Evidence: execution result verified by 13 expected checks
   - Expected: view.source_span() equals `inputs.spans[i]`
   - Expected: columns.source_span(i) equals `inputs.spans[i]`
   - Expected: rows.source_span(node).unwrap() equals `inputs.spans[i]`
   - Expected: left_store.get(node).unwrap() equals `expr_get_left(node)`
   - Expected: left_store.get(node).unwrap() equals `inputs.lefts[i]`
   - Expected: columns.left(i) equals `inputs.lefts[i]`
   - Expected: rows.left(node).unwrap() equals `inputs.lefts[i]`
   - Expected: op_column.get(node).unwrap() equals `expr_get_int(node)`
   - Expected: op_column.get(node).unwrap() equals `inputs.ops[i]`
   - Expected: columns.op(i) equals `inputs.ops[i]`
   - Expected: rows.op(node).unwrap() equals `inputs.ops[i]`
   - Expected: op_column.len() equals `2)  # oracle: two nodes were stored`
   - Expected: left_store.len() equals `2)  # oracle: two nodes were stored`
- Verify overwriting a stored attribute replaces the value without growing the store
   - Expected: op_column.set(inputs.nodes[0], 99).is_ok() is true
   - Expected: op_column.get(inputs.nodes[0]).unwrap() equals `99)  # oracle: the value just written by op_column.set above`
   - Expected: left_store.get(inputs.nodes[0]).unwrap() equals `77)  # oracle: the value just written by left_store.set above`
   - Expected: op_column.len() equals `2)  # oracle: overwrite, not a new slot`
   - Expected: left_store.len() equals `2)  # oracle: overwrite, not a new slot`
   - Expected: op_column.get(inputs.nodes[1]).unwrap() equals `inputs.ops[1])  # oracle: the other node is untouched`
- Verify a missing row, an unset column slot, an absent hash entry and a mismatched column fail instead of reading zero
   - Expected: "missing_row_err:{rows.op(999999).is_err()}" equals `missing_row_err:true`
   - Expected: "unset_slot_err:{op_column.get(999999).is_err()}" equals `unset_slot_err:true`
   - Expected: "absent_entry_err:{left_store.get(999999).is_err()}" equals `absent_entry_err:true`
   - Expected: "negative_node_err:{op_column.set(-1, 7).is_err()}" equals `negative_node_err:true`
   - Expected: "short_column_err:{binary_expr_columns_v1(inputs.nodes, [201], inputs.lefts, inputs.ops).is_err()}" equals `short_column_err:true`


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Build two binary expressions in the compiler AST pool")
val inputs = build_nodes()
step("Fill the reference column and hash-row stores, and the generated op column, from the same attribute values")
val columns = binary_expr_columns_v1(inputs.nodes, inputs.spans, inputs.lefts, inputs.ops).unwrap()
val rows = binary_expr_rows_v1(inputs.nodes, inputs.spans, inputs.lefts, inputs.ops).unwrap()
var op_column = BinaryExprOpColumn.create()
var left_store = BinaryExprLeftStore.create()
for i in 0..inputs.nodes.len():
    expect(op_column.set(inputs.nodes[i], inputs.ops[i]).is_ok()).to_equal(true)
    left_store.set(inputs.nodes[i], inputs.lefts[i])
step("Verify the generated view over the pool, the columns and the rows all return the built values")
for i in 0..inputs.nodes.len():
    val node = inputs.nodes[i]
    val view = BinaryExprView(node: node)
    expect(view.source_span()).to_equal(inputs.spans[i])
    expect(columns.source_span(i)).to_equal(inputs.spans[i])
    expect(rows.source_span(node).unwrap()).to_equal(inputs.spans[i])
    # `left` is selected as a sparse hash store (non-Option branch) and `op`
    # as a column by the committed SDN rules: each generated store answers
    # exactly what the AST pool owner accessor answers.
    expect(left_store.get(node).unwrap()).to_equal(expr_get_left(node))
    expect(left_store.get(node).unwrap()).to_equal(inputs.lefts[i])
    expect(columns.left(i)).to_equal(inputs.lefts[i])
    expect(rows.left(node).unwrap()).to_equal(inputs.lefts[i])
    expect(op_column.get(node).unwrap()).to_equal(expr_get_int(node))
    expect(op_column.get(node).unwrap()).to_equal(inputs.ops[i])
    expect(columns.op(i)).to_equal(inputs.ops[i])
    expect(rows.op(node).unwrap()).to_equal(inputs.ops[i])
expect(op_column.len()).to_equal(2)  # oracle: two nodes were stored
expect(left_store.len()).to_equal(2)  # oracle: two nodes were stored
step("Verify overwriting a stored attribute replaces the value without growing the store")
expect(op_column.set(inputs.nodes[0], 99).is_ok()).to_equal(true)
left_store.set(inputs.nodes[0], 77)
expect(op_column.get(inputs.nodes[0]).unwrap()).to_equal(99)  # oracle: the value just written by op_column.set above
expect(left_store.get(inputs.nodes[0]).unwrap()).to_equal(77)  # oracle: the value just written by left_store.set above
expect(op_column.len()).to_equal(2)  # oracle: overwrite, not a new slot
expect(left_store.len()).to_equal(2)  # oracle: overwrite, not a new slot
expect(op_column.get(inputs.nodes[1]).unwrap()).to_equal(inputs.ops[1])  # oracle: the other node is untouched
step("Verify a missing row, an unset column slot, an absent hash entry and a mismatched column fail instead of reading zero")
expect("missing_row_err:{rows.op(999999).is_err()}").to_equal("missing_row_err:true")
expect("unset_slot_err:{op_column.get(999999).is_err()}").to_equal("unset_slot_err:true")
expect("absent_entry_err:{left_store.get(999999).is_err()}").to_equal("absent_entry_err:true")
expect("negative_node_err:{op_column.set(-1, 7).is_err()}").to_equal("negative_node_err:true")
expect("short_column_err:{binary_expr_columns_v1(inputs.nodes, [201], inputs.lefts, inputs.ops).is_err()}").to_equal("short_column_err:true")
```

</details>

#### keeps a sparse absent entry distinct from an explicitly stored None

- Store a type for one node, an explicit None for another, and nothing for a third
- Verify present, explicit None and absent are three different answers
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: store.get(1).unwrap().unwrap() equals `i64`
   - Expected: store.get(2).is_ok() is true
   - Expected: store.get(2).unwrap().is_none() is true
   - Expected: store.get(3).is_err() is true
   - Expected: store.len() equals `2)  # oracle: two entries stored, the third absent`
- Overwrite a stored value with an explicit None
   - Expected: store.get(1).unwrap().is_none() is true
   - Expected: store.len() equals `2)  # oracle: still two entries; the first is now an explicit None`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Store a type for one node, an explicit None for another, and nothing for a third")
var store = BinaryExprInferredTypeStore.create()
store.set(1, Some("i64"))
store.set(2, None)
step("Verify present, explicit None and absent are three different answers")
expect(store.get(1).unwrap().unwrap()).to_equal("i64")
expect(store.get(2).is_ok()).to_equal(true)
expect(store.get(2).unwrap().is_none()).to_equal(true)
expect(store.get(3).is_err()).to_equal(true)
expect(store.len()).to_equal(2)  # oracle: two entries stored, the third absent
step("Overwrite a stored value with an explicit None")
store.set(1, None)
expect(store.get(1).unwrap().is_none()).to_equal(true)
expect(store.len()).to_equal(2)  # oracle: still two entries; the first is now an explicit None
```

</details>

#### generates the committed view deterministically from the SPL+SDN schema

- Generate the view twice from the schema file and read the committed module
- Verify both generations match each other and the committed file, and carry the semantic-artifact header
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: first equals `second`
   - Expected: committed equals `first`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Generate the view twice from the schema file and read the committed module")
val schema = file_read(NODE_VIEW_SCHEMA_PATH)
val first = node_view_generate_text(schema, NODE_VIEW_SCHEMA_PATH).unwrap()
val second = node_view_generate_text(schema, NODE_VIEW_SCHEMA_PATH).unwrap()
val committed = file_read("src/compiler/10.frontend/generated/binary_expr_view.spl")
step("Verify both generations match each other and the committed file, and carry the semantic-artifact header")
expect(first).to_equal(second)
expect(committed).to_equal(first)
expect(first).to_contain("# @semantic_artifact node_tree compiler.ast")
expect(first).to_contain("schema_digest ")
expect(first).to_contain("AttrId compiler.ast#")
```

</details>

#### rejects a schema whose accessor map names an undeclared attribute

- Generate from a schema that maps an accessor for an attribute it does not declare
- Verify generation fails and names the attribute
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: outcome.is_err() is true
- Generate from a schema whose accessor is not an identifier
   - Expected: refused.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Generate from a schema that maps an accessor for an attribute it does not declare")
val bad = "data_policy:\n    declarations:\n        binary_expr:\n            tree: \"compiler.ast\"\n            view: \"compiler.ast.BinaryExprView\"\n            attributes:\n                left:\n                    type: \"i64\"\n                    required: true\nnode_views:\n    binary_expr:\n        class: \"BinaryExprView\"\n        owner_import: \"compiler.core.ast\"\n        accessors:\n            left: \"expr_get_left\"\n            right: \"expr_get_right\"\n"
step("Verify generation fails and names the attribute")
val outcome = node_view_generate_text(bad, "bad.sdn")
expect(outcome.is_err()).to_equal(true)
expect(outcome.unwrap_err()).to_contain("right")
step("Generate from a schema whose accessor is not an identifier")
val injected = binary_schema_with_accessor("expr_get_left(0) + 1")
val refused = node_view_generate_text(injected, "inject.sdn")
expect(refused.is_err()).to_equal(true)
expect(refused.unwrap_err()).to_contain("must name a function")
```

</details>

#### leaves a semantic-artifact module alone in accessor cleanup

- Run the dummy-accessor cleanup over a generated module and over the same text without the marker
- Verify the marked module is untouched while the unmarked one is rewritten
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: kept["gen.spl"] equals `marked`
   - Expected: rewritten["plain.spl"] == body is false
- Verify a marker without the generated header does not opt a hand-written file out
   - Expected: apply_accessor_fixes(forged, false).0["forged.spl"] == forged["forged.spl"] is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Run the dummy-accessor cleanup over a generated module and over the same text without the marker")
val body = "class V:\n    x: i64\n    fn get_x() -> i64:\n        self.x\nfn use_it(v: V) -> i64:\n    v.get_x()\n"
val marked = "# GENERATED — fixture\n# @semantic_artifact node_tree compiler.ast view V\n# schema_digest 00\n" + body
var sources: Dict<text, text> = {}
sources["gen.spl"] = marked
val kept = apply_accessor_fixes(sources, false).0
var plain: Dict<text, text> = {}
plain["plain.spl"] = body
val rewritten = apply_accessor_fixes(plain, false).0
step("Verify the marked module is untouched while the unmarked one is rewritten")
expect(kept["gen.spl"]).to_equal(marked)
expect(rewritten["plain.spl"] == body).to_equal(false)
step("Verify a marker without the generated header does not opt a hand-written file out")
var forged: Dict<text, text> = {}
forged["forged.spl"] = "# @semantic_artifact node_tree compiler.ast\n" + body
expect(apply_accessor_fixes(forged, false).0["forged.spl"] == forged["forged.spl"]).to_equal(false)
```

</details>

#### emits the storage mechanism selected by a source tag or an SDN rule for each attribute

- Declare the view in SPL with a class-level tag and per-field tags, and bind the owner accessors and stores in SDN
- Verify each attribute header names its mechanism, target and the winning declaration
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: tagged does not contain `class BinaryExprLeftStore:`
   - Expected: tagged does not contain `fn op() -> i64`
- Verify a more specific SDN site hint refines the class tag (a hint) for one field; the schema digest stays, the physical plan digest moves
   - Expected: switched does not contain `fn left() -> i64`
   - Expected: switched.split("\n")[3] equals `digest_tagged`
   - Expected: switched.split("\n")[4] == tagged.split("\n")[4] is false
- Verify a field tag and a disagreeing SDN pin, at the field or tree-wide, are refused with both locations, and an unknown token is refused
   - Expected: conflict.is_err() is true
   - Expected: unknown.is_err() is true
- Verify a column over an Option<T> attribute and a direct attribute without an owner accessor are refused
- Verify a declaration source without a @node_tree class is refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 49 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Declare the view in SPL with a class-level tag and per-field tags, and bind the owner accessors and stores in SDN")
val spl = "@node_tree(\"compiler.ast\")\n@attr_storage(\"direct\")\nclass BinaryExprView:\n    source_span: i64\n    left: i64\n    @attr_storage(\"column\")\n    op: i64\n    @attr_storage(\"sparse_hash\")\n    inferred_type: text?\n"
val bindings = "node_views:\n    binary_expr:\n        class: \"BinaryExprView\"\n        owner_import: \"compiler.core.ast\"\n        accessors:\n            source_span: \"expr_get_span\"\n            left: \"expr_get_left\"\n            op: \"expr_get_int\"\n        stores:\n            left: \"BinaryExprLeftStore\"\n            op: \"BinaryExprOpColumn\"\n            inferred_type: \"BinaryExprInferredTypeStore\"\n"
val tagged = node_view_generate_with_source_text(bindings, "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl").unwrap()
step("Verify each attribute header names its mechanism, target and the winning declaration")
expect(tagged).to_contain("left: i64 required -> direct expr_get_left (spl:src/compiler/10.frontend/pilot_decl.spl:3)")
expect(tagged).to_contain("op: i64 required -> column BinaryExprOpColumn (spl:src/compiler/10.frontend/pilot_decl.spl:7)")
expect(tagged).to_contain("inferred_type: Option<text> optional -> sparse_hash BinaryExprInferredTypeStore (spl:src/compiler/10.frontend/pilot_decl.spl:9)")
expect(tagged).to_contain("class BinaryExprOpColumn:")
expect(tagged.contains("class BinaryExprLeftStore:")).to_equal(false)
expect(tagged).to_contain("    fn left() -> i64:\n        expr_get_left(self.node)")
expect(tagged.contains("fn op() -> i64")).to_equal(false)
step("Verify a more specific SDN site hint refines the class tag (a hint) for one field; the schema digest stays, the physical plan digest moves")
val sdn_left = bindings + "data_policy:\n    rules:\n        left_sparse:\n            site: \"compiler.ast.BinaryExprView.left\"\n            layout: \"sparse_hash\"\n"
val switched = node_view_generate_with_source_text(sdn_left, "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl").unwrap()
expect(switched).to_contain("left: i64 required -> sparse_hash BinaryExprLeftStore (sdn:views.sdn:")
expect(switched).to_contain("class BinaryExprLeftStore:")
expect(switched).to_contain("    fn get(node: i64) -> Result<i64, text>:")
expect(switched.contains("fn left() -> i64")).to_equal(false)
val digest_tagged = tagged.split("\n")[3]
expect(digest_tagged).to_contain("schema_digest ")
expect(switched.split("\n")[3]).to_equal(digest_tagged)
expect(tagged.split("\n")[4]).to_contain("physical_plan_digest ")
expect(switched.split("\n")[4] == tagged.split("\n")[4]).to_equal(false)
step("Verify a field tag and a disagreeing SDN pin, at the field or tree-wide, are refused with both locations, and an unknown token is refused")
val sdn_pin = bindings + "data_policy:\n    rules:\n        op_hash:\n            site: \"compiler.ast.BinaryExprView.op\"\n            layout: \"sparse_hash\"\n            pin: true\n"
val conflict = node_view_generate_with_source_text(sdn_pin, "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl")
expect(conflict.is_err()).to_equal(true)
expect(conflict.unwrap_err()).to_contain("pilot_decl.spl:7")
expect(conflict.unwrap_err()).to_contain("views.sdn:")
val tree_pin = bindings + "data_policy:\n    rules:\n        ast_hash:\n            module: \"compiler.ast\"\n            layout: \"sparse_hash\"\n            pin: true\n"
val wide_conflict = node_view_generate_with_source_text(tree_pin, "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl")
expect(wide_conflict.unwrap_err()).to_contain("pilot_decl.spl:7")  # oracle: the op field pin (column) vs the tree-wide SDN pin
val tree_hint = bindings + "data_policy:\n    rules:\n        ast_hash:\n            module: \"compiler.ast\"\n            layout: \"sparse_hash\"\n"
val tree_hinted = node_view_generate_with_source_text(tree_hint, "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl").unwrap()
expect(tree_hinted).to_contain("op: i64 required -> column BinaryExprOpColumn (spl:")  # oracle: a tree-wide hint never outranks a field pin
expect(tree_hinted).to_contain("left: i64 required -> direct expr_get_left (spl:")  # oracle: the class hint is more specific than the tree hint
val unknown = node_view_generate_with_source_text(bindings, "views.sdn", spl.replace("\"column\"", "\"heap\""), "src/compiler/10.frontend/pilot_decl.spl")
expect(unknown.is_err()).to_equal(true)
expect(unknown.unwrap_err()).to_contain("heap")
step("Verify a column over an Option<T> attribute and a direct attribute without an owner accessor are refused")
val option_column = node_view_generate_with_source_text(bindings, "views.sdn", spl.replace("@attr_storage(\"sparse_hash\")", "@attr_storage(\"column\")"), "src/compiler/10.frontend/pilot_decl.spl")
expect(option_column.unwrap_err()).to_contain("inferred_type")
val no_accessor = node_view_generate_with_source_text(bindings.replace("            source_span: \"expr_get_span\"\n", ""), "views.sdn", spl, "src/compiler/10.frontend/pilot_decl.spl")
expect(no_accessor.unwrap_err()).to_contain("source_span")
step("Verify a declaration source without a @node_tree class is refused")
val untagged = node_view_generate_with_source_text(bindings, "views.sdn", "class Plain:\n    x: i64\n", "src/compiler/10.frontend/plain.spl")
expect(untagged.unwrap_err()).to_contain("no @node_tree")
```

</details>

### Generated BinaryExprViewBuilder & NotInit/Region integration

#### enforces required pilot attributes via generated NotInitNodeV1 builder

- Begin a builder and check its missing attributes and that early finish and scope exit are refused
   - Expected: builder.missing_attrs() equals `["left", "op", "source_span"]`
   - Expected: builder.check_scope_exit().is_err() is true
- Set the required attributes one by one and finish with node id 7
   - Expected: builder.set_attr("left").unwrap() is true
   - Expected: builder.try_finish(7).is_err() is true
   - Expected: builder.is_attr_initialized("left") is true
   - Expected: builder.set_attr("op").unwrap() is true
   - Expected: builder.set_attr("source_span").unwrap() is true
   - Expected: built.node equals `7)  # oracle: the node id passed to try_finish`
   - Expected: builder.check_scope_exit().unwrap() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-003
step("Begin a builder and check its missing attributes and that early finish and scope exit are refused")
var builder = BinaryExprViewBuilder.begin()
expect(builder.missing_attrs()).to_equal(["left", "op", "source_span"])
expect(builder.check_scope_exit().is_err()).to_equal(true)
step("Set the required attributes one by one and finish with node id 7")
expect(builder.set_attr("left").unwrap()).to_equal(true)
expect(builder.try_finish(7).is_err()).to_equal(true)
expect(builder.is_attr_initialized("left")).to_equal(true)
expect(builder.set_attr("op").unwrap()).to_equal(true)
expect(builder.set_attr("source_span").unwrap()).to_equal(true)
val built = builder.try_finish(7).unwrap()
expect(built.node).to_equal(7)  # oracle: the node id passed to try_finish
expect(builder.check_scope_exit().unwrap()).to_equal(true)
```

</details>

#### supports discard on abandoned BinaryExprViewBuilder without leaks

- Discard a half-initialized builder and verify it leaks nothing and refuses a later finish
   - Expected: abandoned.set_attr("op").unwrap() is true
   - Expected: abandoned.discard().unwrap() is true
   - Expected: abandoned.check_scope_exit().unwrap() is true
   - Expected: abandoned.try_finish(8).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-003
step("Discard a half-initialized builder and verify it leaks nothing and refuses a later finish")
var abandoned = BinaryExprViewBuilder.begin()
expect(abandoned.set_attr("op").unwrap()).to_equal(true)
expect(abandoned.discard().unwrap()).to_equal(true)
expect(abandoned.check_scope_exit().unwrap()).to_equal(true)
expect(abandoned.try_finish(8).is_err()).to_equal(true)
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

- `REQ-006`
- `REQ-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4d25c8dfdf9887911898f64d1de168dd27dda264a03a362eed94d37b13e2949a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4d25c8dfdf9887911898f64d1de168dd27dda264a03a362eed94d37b13e2949a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4d25c8dfdf9887911898f64d1de168dd27dda264a03a362eed94d37b13e2949a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 02_integration/compiler/data/ast_node_pool_pilot_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/ast_node_pool_pilot_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/ast_node_pool_pilot_spec.spl:229:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'enforces required pilot attributes via generated NotInitNodeV1 builder' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_node_pool_pilot_spec.spl:245:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'supports discard on abandoned BinaryExprViewBuilder without leaks' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/ast_node_pool_pilot_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
