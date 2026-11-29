# node_view_gen_mcdc_spec

> node_view_gen turns a data-policy schema (declarations, storage rules and a node_views

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_view_gen_mcdc_spec

node_view_gen turns a data-policy schema (declarations, storage rules and a node_views

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
node_view_gen turns a data-policy schema (declarations, storage rules and a node_views
binding) and optional @node_tree class source into the generated view class for one AST
attribute family. It refuses every inconsistent binding with a message. Readers are
compiler authors who regenerate the view and need each refusal pinned.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl
## Compatibility and limitations
The spec generates text only; it does not write the output file, so the file write
failure path stays uncovered.
## Verification guidance and troubleshooting
A RED refusal scenario prints the generator message; the first inconsistency in the
schema wins, so change one field of the base schema at a time.

## Scenarios

### Node view generation

#### generates the view class with each storage mechanism

- Generate from the base schema
- Verify the class and the stores are emitted


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Generate from the base schema")
val out = gen(base_schema()).unwrap()
step("Verify the class and the stores are emitted")
expect(out).to_contain("class V")
expect(out).to_contain("VB")
expect(out).to_contain("VC")
expect(out).to_contain("expr_get_int")
expect(out).to_contain("absent: no b slot for node")  # oracle: the column store absent message
expect(out).to_contain("absent: no c entry for node")  # oracle: the sparse store absent message
```

</details>

#### generates a plain sparse store for a non-optional attribute

- Move b from column to sparse_hash
- Verify the store is still emitted


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Move b from column to sparse_hash")
val out = mutated("\"column\"", "\"sparse_hash\"").unwrap()
step("Verify the store is still emitted")
expect(out).to_contain("VB")
```

</details>

#### refuses text that is not a schema

- Generate from broken text and from an SDN document without declarations
- Verify both are errors


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Generate from broken text and from an SDN document without declarations")
val broken = gen("data_policy: [unclosed")
val empty = gen("node_views:\n    v:\n        class: \"V\"\n")
step("Verify both are errors")
expect(broken.unwrap_err()).to_contain("SDN parse error")
expect(empty.unwrap_err()).to_contain("needs an identifier class")
```

</details>

#### refuses a node_views section that does not name exactly one view

- Add a second view and then rename the section
- Verify the messages


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Add a second view and then rename the section")
val two = gen(base_schema() + "    w:\n        class: \"W\"\n        owner_import: \"compiler.core.ast\"\n")
val none = gen(base_schema().replace("node_views:\n", "node_views_x:\n"))
step("Verify the messages")
expect(two.unwrap_err()).to_contain("exactly one view")
expect(none.unwrap_err()).to_contain("found 0")
```

</details>

#### refuses a bad class, owner import or unknown view class

- Break the class name, the owner import and the declaration link
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Break the class name, the owner import and the declaration link")
val bad_class = mutated("class: \"V\"", "class: \"1V\"")
val bad_owner = mutated("owner_import: \"compiler.core.ast\"", "owner_import: \"compiler..ast\"")
val unknown = mutated("class: \"V\"", "class: \"Zed\"")
step("Verify each message")
expect(bad_class.unwrap_err()).to_contain("needs an identifier class")
expect(bad_owner.unwrap_err()).to_contain("needs an identifier class")
expect(unknown.unwrap_err()).to_contain("no declaration names view class")
```

</details>

#### refuses accessors and stores that name undeclared attributes or bad identifiers

- Break the accessor and store maps one entry at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Break the accessor and store maps one entry at a time")
val acc_undeclared = mutated("            a: \"expr_get_int\"", "            a: \"expr_get_int\"\n            zz: \"f\"")
val acc_bad = mutated("a: \"expr_get_int\"", "a: \"1f\"")
val store_undeclared = mutated("            c: \"VC\"", "            c: \"VC\"\n            zz: \"S\"")
val store_bad = mutated("b: \"VB\"", "b: \"1S\"")
step("Verify each message")
expect(acc_undeclared.unwrap_err()).to_contain("accessor maps undeclared attribute")
expect(acc_bad.unwrap_err()).to_contain("must name a function")
expect(store_undeclared.unwrap_err()).to_contain("store names undeclared attribute")
expect(store_bad.unwrap_err()).to_contain("must name a class")
```

</details>

#### refuses missing owners, missing stores, optional columns and unknown mechanisms

- Remove the accessor, remove a store, make an optional attribute a column, and choose an unknown layout
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Remove the accessor, remove a store, make an optional attribute a column, and choose an unknown layout")
val no_accessor = mutated("            a: \"expr_get_int\"\n", "")
val no_store = mutated("            b: \"VB\"\n", "")
val optional_column = mutated("\"sparse_hash\"", "\"column\"")
val unknown_layout = mutated("\"column\"", "\"tiled\"")
step("Verify each message")
expect(no_accessor.unwrap_err()).to_contain("needs an owner accessor")
expect(no_store.unwrap_err()).to_contain("needs a store class name")
expect(optional_column.unwrap_err()).to_contain("must not be Option")
expect(unknown_layout.unwrap_err()).to_contain("unknown storage mechanism")
```

</details>

### Node tree declarations from source

#### reads an empty source as no declarations

- Read blank source
- Verify nothing was declared
   - Expected: none.decls.len() equals `0`
   - Expected: none.rules.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Read blank source")
val none = node_tree_decls_from_spl_v1("   \n", "a.spl", "owner").unwrap()
step("Verify nothing was declared")
expect(none.decls.len()).to_equal(0)
expect(none.rules.len()).to_equal(0)
```

</details>

#### refuses source without a tree, with two trees, or with a bad tree or class

- Read four malformed sources
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Read four malformed sources")
val no_tree = node_tree_decls_from_spl_v1("class Thing:\n    a: i64\n", "a.spl", "owner")
val two = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\n@node_tree(\"x.z\")\nclass Thing:\n    a: i64\n", "a.spl", "owner")
val bad_tree = node_tree_decls_from_spl_v1("@node_tree(\"x..y\")\nclass Thing:\n    a: i64\n", "a.spl", "owner")
val no_class = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\nfn f():\n    pass\n", "a.spl", "owner")
step("Verify each message")
expect(no_tree.unwrap_err()).to_contain("no @node_tree")
expect(two.unwrap_err()).to_contain("more than one @node_tree")
expect(bad_tree.unwrap_err()).to_contain("dotted tree path")
expect(no_class.unwrap_err()).to_contain("dotted tree path")
```

</details>

#### collects fields, defaults, optionals and attr_storage tags

- Read a public class with a class tag, a field pin, an optional field and a defaulted field
- Verify three declarations and two rules
   - Expected: read.unwrap().decls.len() equals `3`
   - Expected: read.unwrap().rules.len() equals `2)  # oracle: one class hint and one field pin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Read a public class with a class tag, a field pin, an optional field and a defaulted field")
val source = "@node_tree(\"x.y\")\n@attr_storage(\"column\")\npub class Thing:\n    a: i64\n    @attr_storage(\"sparse_hash\")\n    b: Option<text>\n    c: i64 = 3\n"
val read = node_tree_decls_from_spl_v1(source, "a.spl", "owner")
step("Verify three declarations and two rules")
expect(read.is_ok()).to_be(true)
expect(read.unwrap().decls.len()).to_equal(3)
expect(read.unwrap().rules.len()).to_equal(2)  # oracle: one class hint and one field pin
```

</details>

#### merges source declarations into a generated view

- Generate with an empty source and with a malformed one
- Verify the empty source is accepted and the malformed one is refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Generate with an empty source and with a malformed one")
val same = node_view_generate_with_source_text(base_schema(), "spec.sdn", "", "a.spl")
val bad = node_view_generate_with_source_text(base_schema(), "spec.sdn", "class Thing:\n    a: i64\n", "a.spl")
step("Verify the empty source is accepted and the malformed one is refused")
expect(same.is_ok()).to_be(true)
expect(bad.unwrap_err()).to_contain("no @node_tree")
```

</details>

### Node view generation, finer cases

#### sorts accessor keys and accepts digits and underscores in identifiers

- List accessors out of order and use identifiers with digits and underscores
- Verify generation succeeds and the identifiers are emitted


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("List accessors out of order and use identifiers with digits and underscores")
val out = mutated("            a: \"expr_get_int\"", "            c: \"get_c2\"\n            a: \"expr_get_int_2\"")
step("Verify generation succeeds and the identifiers are emitted")
expect(out.unwrap()).to_contain("expr_get_int_2")
```

</details>

#### emits no owner accessors when no attribute is direct

- Move attribute a to a sparse store as well
- Verify the view is generated


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Move attribute a to a sparse store as well")
val extra_rule = "        r3:\n            site: \"compiler.ast.V.a\"\n            layout: \"sparse_hash\"\n            pin: true\nnode_views:"
val schema = base_schema().replace("node_views:", extra_rule).replace("            b: \"VB\"", "            a: \"VA\"\n            b: \"VB\"")
val out = gen(schema)
step("Verify the view is generated")
expect(out.is_ok()).to_be(true)
expect(out.unwrap()).to_contain("VA")
```

</details>

#### refuses a type that is not an identifier path and a tree that is not a dotted path

- Add a generic attribute, and break the tree path
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Add a generic attribute, and break the tree path")
val generic_attr = base_schema().replace("                c:\n", "                d:\n                    type: \"Dict\"\n                    args: [\"text\", \"i64\"]\n                c:\n")
val bad_tree = mutated("tree: \"compiler.ast\"", "tree: \"compiler..ast\"")
step("Verify each message")
expect(gen(generic_attr).unwrap_err()).to_contain("not an identifier path")
expect(bad_tree.unwrap_err()).to_contain("must be a dotted identifier path")
```

</details>

#### refuses a rule row the policy reader rejects and conflicting declarations

- Add a rule row with an unsupported key, and a second declaration that retypes attribute a
- Verify both are refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-01
step("Add a rule row with an unsupported key, and a second declaration that retypes attribute a")
val bad_rule = base_schema().replace("node_views:", "        r9:\n            site: \"compiler.ast.V.a\"\n            selector: \"x\"\nnode_views:")
val retyped = base_schema().replace("    rules:\n", "        w:\n            tree: \"compiler.ast\"\n            view: \"compiler.ast.V\"\n            attributes:\n                a:\n                    type: \"text\"\n                    required: true\n    rules:\n")
step("Verify both are refused")
expect(gen(bad_rule).unwrap_err()).to_contain("not supported by the V1 resolver")
expect(gen(retyped).unwrap_err()).to_contain("conflicts with")
```

</details>

### Node tree source forms

#### refuses an annotation that is not closed and reads unquoted or short arguments

- Read a tree annotation without a closing parenthesis, then unquoted and one-character storage arguments
- Verify the open annotation finds no tree and the others read
   - Expected: unquoted.unwrap().rules.len() equals `1`
   - Expected: short.unwrap().rules.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Read a tree annotation without a closing parenthesis, then unquoted and one-character storage arguments")
val open_paren = node_tree_decls_from_spl_v1("@node_tree(\"x.y\"\nclass Thing:\n    a: i64\n", "a.spl", "o")
val unquoted = node_tree_decls_from_spl_v1("@node_tree(x.y)\n@attr_storage(column)\nclass Thing:\n    a: i64\n", "a.spl", "o")
val short = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\nclass Thing:\n    @attr_storage(c)\n    a: i64\n", "a.spl", "o")
step("Verify the open annotation finds no tree and the others read")
expect(open_paren.unwrap_err()).to_contain("no @node_tree")
expect(unquoted.unwrap().rules.len()).to_equal(1)
expect(short.unwrap().rules.len()).to_equal(1)
```

</details>

#### refuses class headers with generic or base parameters and reads several field type forms

- Read a generic class, a class with a base, and a plain class with optional, generic and plain fields
- Verify the headers are refused with the class name and the plain class reads three declarations
   - Expected: plain.unwrap().decls.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-VIEW-02
step("Read a generic class, a class with a base, and a plain class with optional, generic and plain fields")
val generic = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\nclass Thing<T>:\n    a: i64\n", "a.spl", "o")
val based = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\nclass Thing(Base):\n    a: i64\n", "a.spl", "o")
val plain = node_tree_decls_from_spl_v1("@node_tree(\"x.y\")\nclass Thing:\n    a: text?\n    b: Dict<text, i64>\n    c: i64\n", "a.spl", "o")
step("Verify the headers are refused with the class name and the plain class reads three declarations")
expect(generic.unwrap_err()).to_contain("class 'Thing'")
expect(based.unwrap_err()).to_contain("class 'Thing'")
expect(plain.unwrap().decls.len()).to_equal(3)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `c791fd4b62198bdd4e9b15d070edf33e0186ad7db16ab700555ead6c1360ba4d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `c791fd4b62198bdd4e9b15d070edf33e0186ad7db16ab700555ead6c1360ba4d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `c791fd4b62198bdd4e9b15d070edf33e0186ad7db16ab700555ead6c1360ba4d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl
mirror: doc/06_spec/01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 6 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/app/compiler_schema/coverage/node_view_gen_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, traceability, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
