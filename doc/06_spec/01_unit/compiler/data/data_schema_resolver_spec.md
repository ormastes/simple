# data_schema_resolver_spec

> The shared data schema resolver turns attribute declarations written in SPL

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_schema_resolver_spec

The shared data schema resolver turns attribute declarations written in SPL

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/data_schema_resolver_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The shared data schema resolver turns attribute declarations written in SPL
source and in SDN build configuration into one typed logical surface, and
resolves layout and collection policy rules with the plan's fixed precedence.
Readers are compiler and build-configuration authors who need to know when two
declarations merge, when they conflict, and which rule wins.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
(W1, sections 3.2, 8.3-8.5; acceptance ATTR-01..06). Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/data_schema_resolver_spec.spl
## Compatibility and limitations
SPL declarations are given as constructed declaration lists; the frontend
`@node_tree` adapter that produces them from parsed classes is W2. No accessor
is generated and nothing is lowered. Interpreter lane only.
## Verification guidance and troubleshooting
A RED on the digest scenarios means the canonical form changed: review whether
the change is semantic before updating any expected digest relationship.

## Scenarios

### Shared SPL and SDN data schema resolver

#### merges identical SPL and SDN declarations of one attribute into one canonical type

- Declare BinaryNode in SPL, and again in an equivalent SDN document
- Resolve both declarations together as one schema
- Verify one canonical type per attribute, both provenances kept, and one digest for every origin
   - Exec capture: after_step
   - Evidence: execution result verified by 10 expected checks
   - Expected: spl_surface.attrs.len() equals `4)  # oracle: four attributes declared on BinaryNode`
   - Expected: dual.attrs.len() equals `4)  # oracle: SPL and SDN name the same four attributes`
   - Expected: dual.attrs[0].name equals `left`
   - Expected: dual.attrs[0].type_canonical equals `compiler.ast.ExprRef`
   - Expected: dual.attrs[0].provenances.len() equals `2)  # oracle: one SPL and one SDN declaration of `left``
   - Expected: dual.attrs[0].id.ordinal equals `1)  # oracle: ordinals follow canonical-name order; `left` sorts first`
   - Expected: sdn_decls[0].provenance.line equals `11)  # oracle: `left:` is line 11 of binary_node_sdn_text`
   - Expected: sdn_surface.schema_digest equals `spl_surface.schema_digest`
   - Expected: dual.schema_digest equals `spl_surface.schema_digest`
   - Expected: spl_surface.schema_digest.len() equals `64)  # oracle: SHA-256 lower hex`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-01
# @req REQ-ATTR-04
step("Declare BinaryNode in SPL, and again in an equivalent SDN document")
val spl_surface = resolve(binary_node_spl()).unwrap()
val sdn_decls = data_schema_decls_from_sdn_v1(binary_node_sdn_text(), "config/data_policy.sdn", "compiler.ast").unwrap()
val sdn_surface = resolve(sdn_decls).unwrap()
step("Resolve both declarations together as one schema")
var both = binary_node_spl()
for d in sdn_decls:
    both.push(d)
val dual = resolve(both).unwrap()
step("Verify one canonical type per attribute, both provenances kept, and one digest for every origin")
expect(spl_surface.attrs.len()).to_equal(4)  # oracle: four attributes declared on BinaryNode
expect(dual.attrs.len()).to_equal(4)  # oracle: SPL and SDN name the same four attributes
expect(dual.attrs[0].name).to_equal("left")
expect(dual.attrs[0].type_canonical).to_equal("compiler.ast.ExprRef")
expect(dual.attrs[0].provenances.len()).to_equal(2)  # oracle: one SPL and one SDN declaration of `left`
expect(dual.attrs[0].id.ordinal).to_equal(1)  # oracle: ordinals follow canonical-name order; `left` sorts first
expect(sdn_decls[0].provenance.line).to_equal(11)  # oracle: `left:` is line 11 of binary_node_sdn_text
expect(sdn_surface.schema_digest).to_equal(spl_surface.schema_digest)
expect(dual.schema_digest).to_equal(spl_surface.schema_digest)
expect(spl_surface.schema_digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
```

</details>

#### rejects a conflicting type and names both provenances

- Declare source_span as SourceSpan in SPL and as text in SDN
- Declare a generic qualifier difference and a requiredness difference
- Declare two different defaults for one attribute
- Verify each conflict is an error that names both declaration sites
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: diag.kind == DataSchemaErrorKindV1.TypeConflict is true
   - Expected: diag.subject equals `source_span`
   - Expected: diag.message contains `src/compiler/10.frontend/core/ast_nodes.spl:2`
   - Expected: diag.message contains `config/data_policy.sdn:9`
   - Expected: qualifier.kind == DataSchemaErrorKindV1.TypeConflict is true
   - Expected: req.kind == DataSchemaErrorKindV1.RequirednessConflict is true
   - Expected: defaults.kind == DataSchemaErrorKindV1.DefaultConflict is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-02
step("Declare source_span as SourceSpan in SPL and as text in SDN")
val diag = first_diag(resolve([
    attr("compiler.ast.BinaryNode", "source_span", "compiler.SourceSpan", DataRequirednessV1.Required, spl_at(2)),
    attr("compiler.ast.BinaryNode", "source_span", "text", DataRequirednessV1.Required, sdn_at(9))]))
step("Declare a generic qualifier difference and a requiredness difference")
val qualifier = first_diag(resolve([
    attr("compiler.ast.BinaryNode", "span", "compiler.SourceSpan", DataRequirednessV1.Required, spl_at(2)),
    data_attr_decl_v1("compiler.ast", "compiler.ast.UnaryNode", "span",
        data_type_ref_v1("Option", ["compiler.SourceSpan"]), DataRequirednessV1.Required, "", sdn_at(4))]))
val req = first_diag(resolve([
    attr("compiler.ast.BinaryNode", "note", "text", DataRequirednessV1.Required, spl_at(2)),
    attr("compiler.ast.BinaryNode", "note", "text", DataRequirednessV1.Optional, sdn_at(3))]))
step("Declare two different defaults for one attribute")
val defaults = first_diag(resolve([
    data_attr_decl_v1("compiler.ast", "compiler.ast.N", "depth", data_type_ref_v1("i64", []), DataRequirednessV1.Defaulted, "0", spl_at(2)),
    data_attr_decl_v1("compiler.ast", "compiler.ast.M", "depth", data_type_ref_v1("i64", []), DataRequirednessV1.Defaulted, "1", sdn_at(6))]))
step("Verify each conflict is an error that names both declaration sites")
expect(diag.kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(diag.subject).to_equal("source_span")
expect(diag.message.contains("src/compiler/10.frontend/core/ast_nodes.spl:2")).to_equal(true)
expect(diag.message.contains("config/data_policy.sdn:9")).to_equal(true)
expect(qualifier.kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(req.kind == DataSchemaErrorKindV1.RequirednessConflict).to_equal(true)
expect(defaults.kind == DataSchemaErrorKindV1.DefaultConflict).to_equal(true)
```

</details>

#### keeps distinct nominal ids distinct over the same machine type

- Declare owner as RegionId on one view and as ObjId on another
- Declare left through an explicit alias, then through a malformed alias table
- Verify distinct nominal IDs conflict, a declared alias merges, and a bad alias table is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: diag.kind == DataSchemaErrorKindV1.TypeConflict is true
   - Expected: surface.attrs[0].type_canonical equals `compiler.ast.ExprRef`
   - Expected: two_targets.is_err() is true
   - Expected: cycle.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-03
step("Declare owner as RegionId on one view and as ObjId on another")
val diag = first_diag(resolve([
    attr("compiler.ast.RegionNode", "owner", "compiler.RegionId", DataRequirednessV1.Required, spl_at(2)),
    attr("compiler.ast.ObjectNode", "owner", "compiler.ObjId", DataRequirednessV1.Required, spl_at(7))]))
step("Declare left through an explicit alias, then through a malformed alias table")
val aliased = [attr("compiler.ast.BinaryNode", "left", "compiler.ast.ExprRef", DataRequirednessV1.Required, spl_at(3)),
               attr("compiler.ast.CallNode", "left", "compiler.ast.ExprHandle", DataRequirednessV1.Required, sdn_at(5))]
val surface = data_schema_resolve_v1(ast_authority(), aliased,
    [data_type_alias_v1("compiler.ast.ExprHandle", "compiler.ast.ExprRef")]).unwrap()
val two_targets = data_schema_resolve_v1(ast_authority(), aliased,
    [data_type_alias_v1("compiler.ast.ExprHandle", "compiler.ast.ExprRef"),
     data_type_alias_v1("compiler.ast.ExprHandle", "compiler.ObjId")])
val cycle = data_schema_resolve_v1(ast_authority(), aliased,
    [data_type_alias_v1("compiler.A", "compiler.B"), data_type_alias_v1("compiler.B", "compiler.A")])
step("Verify distinct nominal IDs conflict, a declared alias merges, and a bad alias table is refused")
expect(diag.kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(surface.attrs[0].type_canonical).to_equal("compiler.ast.ExprRef")
expect(two_targets.is_err()).to_equal(true)
expect(cycle.is_err()).to_equal(true)
```

</details>

#### rejects two equal-specificity rules instead of letting file order win

- Write two build hints at the same specificity that disagree
- Write a source pin and a build pin that disagree
- Verify both orders fail the same way, and any build pin contradicting a binding source pin fails
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: forward.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule is true
   - Expected: backward.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule is true
   - Expected: layout_choice([src_pin, build_pin]).unwrap_err().kind == DataSchemaErrorKindV1.PinConflict is true
   - Expected: layout_choice([src_pin, module_soa]).unwrap_err().kind == DataSchemaErrorKindV1.PinConflict is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Write two build hints at the same specificity that disagree")
val hint_a = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "soa", false, sdn_at(3))
val hint_b = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "aosoa", false, sdn_at(9))
val forward = layout_choice([hint_a, hint_b])
val backward = layout_choice([hint_b, hint_a])
step("Write a source pin and a build pin that disagree")
val src_pin = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "aos", false, spl_at(1))
val build_pin = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "soa", false, sdn_at(20))
val module_soa = layout_rule("compiler.ast", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "soa", false, sdn_at(41))
step("Verify both orders fail the same way, and any build pin contradicting a binding source pin fails")
expect(forward.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule).to_equal(true)
expect(backward.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule).to_equal(true)
expect(layout_choice([src_pin, build_pin]).unwrap_err().kind == DataSchemaErrorKindV1.PinConflict).to_equal(true)
expect(layout_choice([src_pin, module_soa]).unwrap_err().kind == DataSchemaErrorKindV1.PinConflict).to_equal(true)
```

</details>

#### applies plan 8.4 precedence: pins over hints, specific over general, build refining source

- Combine pins, hints and defaults of different specificity and origin
- Verify each winner and the versioned default when no rule applies
   - Exec capture: after_step
   - Evidence: execution result verified by 8 expected checks
   - Expected: layout_choice([soft_src, build_pin]).unwrap().choice equals `soa`
   - Expected: layout_choice([module_pin, build_pin]).unwrap().choice equals `soa`
   - Expected: layout_choice([module_hint, type_hint]).unwrap().choice equals `soa`
   - Expected: layout_choice([source_type_hint, type_hint]).unwrap().choice equals `soa`
   - Expected: layout_choice([type_hint, soft_src]).unwrap().choice equals `aos`
   - Expected: fallback.choice equals `auto`
   - Expected: fallback.from_default is true
   - Expected: data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [col, build_pin], "auto").unwrap().choice equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Combine pins, hints and defaults of different specificity and origin")
val soft_src = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "aos", true, spl_at(1))
val build_pin = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "soa", false, sdn_at(20))
val module_pin = layout_rule("compiler.ast", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "aos", false, sdn_at(40))
val module_hint = layout_rule("compiler.ast", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Hint, "aos", false, spl_at(1))
val type_hint = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "soa", false, sdn_at(3))
val source_type_hint = layout_rule("compiler.ast.BinaryNode", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "aos", false, spl_at(8))
val col = data_policy_rule_v1(DataPolicyKindV1.Collection, "compiler.resolve.symbols", DataRuleSpecificityV1.ExactSite,
    DataRuleStrengthV1.Pin, "hash", false, sdn_at(30))
step("Verify each winner and the versioned default when no rule applies")
expect(layout_choice([soft_src, build_pin]).unwrap().choice).to_equal("soa")
expect(layout_choice([module_pin, build_pin]).unwrap().choice).to_equal("soa")
expect(layout_choice([module_hint, type_hint]).unwrap().choice).to_equal("soa")
expect(layout_choice([source_type_hint, type_hint]).unwrap().choice).to_equal("soa")
expect(layout_choice([type_hint, soft_src]).unwrap().choice).to_equal("aos")
val fallback = layout_choice([col]).unwrap()
expect(fallback.choice).to_equal("auto")
expect(fallback.from_default).to_equal(true)
expect(data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [col, build_pin], "auto").unwrap().choice).to_equal("hash")
```

</details>

#### resolves SDN collection and layout rule rows to the same rules as SPL

- Write a collection pin and a layout hint as SDN rule rows
- Verify each row keeps its policy kind, specificity, strength and choice
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: rules.len() equals `2)  # oracle: two rule rows in the document`
   - Expected: col.choice equals `hash`
   - Expected: lay.choice equals `soa`
   - Expected: data_rule_specificity_rank_v1(rules[0].specificity) equals `1)  # oracle: rows sort by name; compiler_nodes is a module rule`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Write a collection pin and a layout hint as SDN rule rows")
val sdn = "data_policy:\n    rules:\n        symbol_map:\n            site: \"compiler.resolve.symbols\"\n            algorithm: \"hash\"\n            pin: true\n        compiler_nodes:\n            module: \"compiler.ast\"\n            layout: \"soa\"\n"
val rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "compiler.ast").unwrap()
step("Verify each row keeps its policy kind, specificity, strength and choice")
expect(rules.len()).to_equal(2)  # oracle: two rule rows in the document
val col = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, rules, "auto").unwrap()
val lay = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, rules, "auto").unwrap()
expect(col.choice).to_equal("hash")
expect(lay.choice).to_equal("soa")
expect(data_rule_specificity_rank_v1(rules[0].specificity)).to_equal(1)  # oracle: rows sort by name; compiler_nodes is a module rule
```

</details>

#### rejects SDN that is malformed, duplicated, or selects trace events at runtime

- Load SDN with a duplicate key, a missing type, a missing tree and a non-boolean required
- Load SDN that tries to select trace events through profiles
- Load a scalar default
- Verify every malformed document is a diagnostic and a scalar default is kept as text
   - Exec capture: after_step
   - Evidence: execution result verified by 8 expected checks
   - Expected: dup_diags[0].kind == DataSchemaErrorKindV1.InvalidDeclaration is true
   - Expected: dup_diags[0].message contains `duplicate`
   - Expected: data_schema_decls_from_sdn_v1(no_type, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_schema_decls_from_sdn_v1(no_tree, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_schema_decls_from_sdn_v1(bad_required, "c.sdn", "compiler.ast").is_err() is true
   - Expected: event_diags[0].message contains `aspect params`
   - Expected: data_schema_decls_from_sdn_v1(events, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_policy_rules_from_sdn_v1(profiles_any, "c.sdn", "compiler.ast").is_err() is true
- Load rule rows with two subjects, two choices, a non-boolean pin, an unsupported key, and a non-mapping rules value
   - Expected: data_policy_rules_from_sdn_v1(two_subjects, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_policy_rules_from_sdn_v1(two_choices, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_policy_rules_from_sdn_v1(bad_pin, "c.sdn", "compiler.ast").is_err() is true
   - Expected: unsupported_diags[0].message contains `implementations`
   - Expected: data_policy_rules_from_sdn_v1(overridable, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_policy_rules_from_sdn_v1(flat_rules, "c.sdn", "compiler.ast").is_err() is true
   - Expected: data_requiredness_code_v1(defaulted[0].requiredness) equals `3)  # oracle: Defaulted code`
   - Expected: defaulted[0].default_value equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Load SDN with a duplicate key, a missing type, a missing tree and a non-boolean required")
val dup = sdn_node("            tree: \"compiler.ast\"\n            view: \"compiler.ast.N\"\n            attributes:\n                a:\n                    type: \"text\"\n                    required: true\n                a:\n                    type: \"i64\"\n                    required: true\n")
val no_type = sdn_node("            tree: \"compiler.ast\"\n            view: \"compiler.ast.N\"\n            attributes:\n                a:\n                    required: true\n")
val no_tree = sdn_node("            view: \"compiler.ast.N\"\n            attributes:\n                a:\n                    type: \"text\"\n")
val bad_required = sdn_node("            tree: \"compiler.ast\"\n            view: \"compiler.ast.N\"\n            attributes:\n                a:\n                    type: \"text\"\n                    required: \"yes\"\n")
step("Load SDN that tries to select trace events through profiles")
val events = "data_policy:\n    profiles:\n        compiler_data:\n            events: [\"data_field\"]\n"
val profiles_any = "data_policy:\n    profiles:\n        compiler_data:\n            sampling: \"bounded\"\n"
step("Load a scalar default")
val int_default = sdn_node("            tree: \"compiler.ast\"\n            view: \"compiler.ast.N\"\n            attributes:\n                depth:\n                    type: \"i64\"\n                    default: 0\n")
step("Verify every malformed document is a diagnostic and a scalar default is kept as text")
val dup_diags = data_schema_decls_from_sdn_v1(dup, "config/dup.sdn", "compiler.ast").unwrap_err()
expect(dup_diags[0].kind == DataSchemaErrorKindV1.InvalidDeclaration).to_equal(true)
expect(dup_diags[0].message.contains("duplicate")).to_equal(true)
expect(data_schema_decls_from_sdn_v1(no_type, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_schema_decls_from_sdn_v1(no_tree, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_schema_decls_from_sdn_v1(bad_required, "c.sdn", "compiler.ast").is_err()).to_equal(true)
val event_diags = data_policy_rules_from_sdn_v1(events, "c.sdn", "compiler.ast").unwrap_err()
expect(event_diags[0].message.contains("aspect params")).to_equal(true)
expect(data_schema_decls_from_sdn_v1(events, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_policy_rules_from_sdn_v1(profiles_any, "c.sdn", "compiler.ast").is_err()).to_equal(true)
step("Load rule rows with two subjects, two choices, a non-boolean pin, an unsupported key, and a non-mapping rules value")
val rule_head = "data_policy:\n    rules:\n        r:\n"
val two_subjects = rule_head + "            site: \"a\"\n            module: \"b\"\n            layout: \"soa\"\n"
val two_choices = rule_head + "            site: \"a\"\n            layout: \"soa\"\n            algorithm: \"hash\"\n"
val bad_pin = rule_head + "            site: \"a\"\n            layout: \"soa\"\n            pin: \"yes\"\n"
val unsupported = rule_head + "            site: \"a\"\n            algorithm: \"auto\"\n            implementations: [\"linear\", \"avl\"]\n"
val overridable = rule_head + "            site: \"a\"\n            layout: \"soa\"\n            pin: true\n            overridable: true\n"
val flat_rules = "data_policy:\n    rules: 3\n"
expect(data_policy_rules_from_sdn_v1(two_subjects, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_policy_rules_from_sdn_v1(two_choices, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_policy_rules_from_sdn_v1(bad_pin, "c.sdn", "compiler.ast").is_err()).to_equal(true)
val unsupported_diags = data_policy_rules_from_sdn_v1(unsupported, "c.sdn", "compiler.ast").unwrap_err()
expect(unsupported_diags[0].message.contains("implementations")).to_equal(true)
expect(data_policy_rules_from_sdn_v1(overridable, "c.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_policy_rules_from_sdn_v1(flat_rules, "c.sdn", "compiler.ast").is_err()).to_equal(true)
val defaulted = data_schema_decls_from_sdn_v1(int_default, "c.sdn", "compiler.ast").unwrap()
expect(data_requiredness_code_v1(defaulted[0].requiredness)).to_equal(3)  # oracle: Defaulted code
expect(defaulted[0].default_value).to_equal("0")
```

</details>

#### keeps the schema digest stable under reordering and changes it for a semantic edit

- Resolve BinaryNode forwards, backwards, and with one attribute made optional
- Verify reordering keeps the digest and the semantic edit changes it
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: a.schema_digest equals `b.schema_digest`
   - Expected: c.schema_digest == a.schema_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Resolve BinaryNode forwards, backwards, and with one attribute made optional")
val forward = binary_node_spl()
val a = resolve(forward).unwrap()
val b = resolve([forward[3], forward[2], forward[1], forward[0]]).unwrap()
var changed = binary_node_spl()
changed[3] = attr("compiler.ast.BinaryNode", "operator", "compiler.ast.BinaryOp", DataRequirednessV1.Optional, spl_at(5))
val c = resolve(changed).unwrap()
step("Verify reordering keeps the digest and the semantic edit changes it")
expect(a.schema_digest).to_equal(b.schema_digest)
expect(c.schema_digest == a.schema_digest).to_equal(false)
```

</details>

#### refuses inconsistent requiredness, nested generic text and schema injection without authority

- Declare a required attribute with a default, and a nested generic argument
- Inject an attribute from an outside owner and from another tree
- Verify each declaration is refused with its reason and location
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: first_diag(resolve([required_with_default])).kind == DataSchemaErrorKindV1.InvalidDeclaration is true
   - Expected: first_diag(resolve([nested])).kind == DataSchemaErrorKindV1.InvalidDeclaration is true
   - Expected: injected.kind == DataSchemaErrorKindV1.UnauthorizedInjection is true
   - Expected: injected.message contains `vendor/pkg/policy.sdn:4`
   - Expected: other_tree.kind == DataSchemaErrorKindV1.UnauthorizedInjection is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-06
step("Declare a required attribute with a default, and a nested generic argument")
val required_with_default = data_attr_decl_v1("compiler.ast", "compiler.ast.N", "depth", data_type_ref_v1("i64", []),
    DataRequirednessV1.Required, "0", spl_at(2))
val nested = data_attr_decl_v1("compiler.ast", "compiler.ast.N", "x", data_type_ref_v1("Option", ["Option<text>"]),
    DataRequirednessV1.Required, "", spl_at(2))
step("Inject an attribute from an outside owner and from another tree")
val outsider = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "vendor/pkg/policy.sdn", 4, "vendor.pkg")
val injected = first_diag(resolve([
    attr("compiler.ast.BinaryNode", "left", "compiler.ast.ExprRef", DataRequirednessV1.Required, spl_at(3)),
    attr("compiler.ast.BinaryNode", "secret", "text", DataRequirednessV1.Optional, outsider)]))
val other_tree = first_diag(resolve([data_attr_decl_v1("compiler.hir", "compiler.hir.X", "left",
    data_type_ref_v1("compiler.ast.ExprRef", []), DataRequirednessV1.Required, "", spl_at(3))]))
step("Verify each declaration is refused with its reason and location")
expect(first_diag(resolve([required_with_default])).kind == DataSchemaErrorKindV1.InvalidDeclaration).to_equal(true)
expect(first_diag(resolve([nested])).kind == DataSchemaErrorKindV1.InvalidDeclaration).to_equal(true)
expect(injected.kind == DataSchemaErrorKindV1.UnauthorizedInjection).to_equal(true)
expect(injected.message.contains("vendor/pkg/policy.sdn:4")).to_equal(true)
expect(other_tree.kind == DataSchemaErrorKindV1.UnauthorizedInjection).to_equal(true)
```

</details>

#### resolves a node attribute's storage mechanism through the one rule resolver and refuses conflicting pins

- Write storage rules for one attribute: field tag (source pin), class tag (source hint), SDN site/module rows
- Verify plan 8.4 order: the field pin binds, a build rule refines the class hint, the class hint beats the tree hint
   - Exec capture: after_step
   - Evidence: execution result verified by 9 expected checks
   - Expected: tagged.choice equals `"sparse_hash")  # oracle: the field tag is a source pin; hints never outrank it`
   - Expected: tagged.from_default is false
   - Expected: data_decl_provenance_text_v1(tagged.provenances[0]) equals `spl:src/compiler/10.frontend/core/ast_nodes.spl:12`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, class_tag, sdn_field_hint], "direct").unwrap().choice equals `"column")  # oracle: a more specific build hint refines the class hint`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, class_tag], "direct").unwrap().choice equals `"direct")  # oracle: class hint (OwningType) over tree hint (Module`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "op", [class_tag, sdn_tree_pin], "direct").unwrap().choice equals `"column")  # oracle: a build pin outranks a source hint at any specificity`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, other_field], "direct").unwrap().choice equals `"column")  # oracle: a rule for another field does not apply`
   - Expected: fallback.choice equals `direct`
   - Expected: fallback.from_default is true
- Verify a field tag and a disagreeing SDN pin anywhere in the chain are a PinConflict naming both locations, in either order
   - Expected: forward.is_err() is true
   - Expected: forward.unwrap_err().kind == DataSchemaErrorKindV1.PinConflict is true
   - Expected: forward.unwrap_err().message equals `backward.unwrap_err().message`
   - Expected: forward.unwrap_err().message contains `ast_nodes.spl:12`
   - Expected: forward.unwrap_err().message contains `data_policy.sdn:31`
   - Expected: wide.unwrap_err().kind == DataSchemaErrorKindV1.PinConflict is true
   - Expected: wide.unwrap_err().message contains `data_policy.sdn:41`
   - Expected: ambiguous.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule is true
- Verify SDN site and module rows feed the same resolver
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "op", rows, "direct").unwrap().choice equals `column`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "left", rows, "direct").unwrap().choice equals `direct`
   - Expected: data_attr_storage_resolve_v1("compiler.ast", view, "left", rows, "direct").unwrap().from_default is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-07
step("Write storage rules for one attribute: field tag (source pin), class tag (source hint), SDN site/module rows")
val view = "compiler.ast.BinaryExprView"
val field_tag = layout_rule(view + ".op", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "sparse_hash", false, spl_at(12))
val class_tag = layout_rule(view, DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "direct", false, spl_at(10))
val sdn_field_hint = layout_rule(view + ".op", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Hint, "column", false, sdn_at(30))
val sdn_field_pin = layout_rule(view + ".op", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "column", false, sdn_at(31))
val sdn_tree_hint = layout_rule("compiler.ast", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Hint, "column", false, sdn_at(40))
val sdn_tree_pin = layout_rule("compiler.ast", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "column", false, sdn_at(41))
val other_field = layout_rule(view + ".left", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "sparse_hash", false, sdn_at(50))
step("Verify plan 8.4 order: the field pin binds, a build rule refines the class hint, the class hint beats the tree hint")
val tagged = data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, class_tag, sdn_field_hint, field_tag], "direct").unwrap()
expect(tagged.choice).to_equal("sparse_hash")  # oracle: the field tag is a source pin; hints never outrank it
expect(tagged.from_default).to_equal(false)
expect(data_decl_provenance_text_v1(tagged.provenances[0])).to_equal("spl:src/compiler/10.frontend/core/ast_nodes.spl:12")
expect(data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, class_tag, sdn_field_hint], "direct").unwrap().choice).to_equal("column")  # oracle: a more specific build hint refines the class hint
expect(data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, class_tag], "direct").unwrap().choice).to_equal("direct")  # oracle: class hint (OwningType) over tree hint (Module)
expect(data_attr_storage_resolve_v1("compiler.ast", view, "op", [class_tag, sdn_tree_pin], "direct").unwrap().choice).to_equal("column")  # oracle: a build pin outranks a source hint at any specificity
expect(data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_hint, other_field], "direct").unwrap().choice).to_equal("column")  # oracle: a rule for another field does not apply
val fallback = data_attr_storage_resolve_v1("compiler.ast", view, "op", [other_field], "direct").unwrap()
expect(fallback.choice).to_equal("direct")
expect(fallback.from_default).to_equal(true)
step("Verify a field tag and a disagreeing SDN pin anywhere in the chain are a PinConflict naming both locations, in either order")
val forward = data_attr_storage_resolve_v1("compiler.ast", view, "op", [field_tag, sdn_field_pin], "direct")
val backward = data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_field_pin, field_tag], "direct")
expect(forward.is_err()).to_equal(true)
expect(forward.unwrap_err().kind == DataSchemaErrorKindV1.PinConflict).to_equal(true)
expect(forward.unwrap_err().message).to_equal(backward.unwrap_err().message)
expect(forward.unwrap_err().message.contains("ast_nodes.spl:12")).to_equal(true)
expect(forward.unwrap_err().message.contains("data_policy.sdn:31")).to_equal(true)
val wide = data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_tree_pin, class_tag, field_tag], "direct")
expect(wide.unwrap_err().kind == DataSchemaErrorKindV1.PinConflict).to_equal(true)  # oracle: a tree-wide build pin may not contradict a field source pin
expect(wide.unwrap_err().message.contains("data_policy.sdn:41")).to_equal(true)
val ambiguous = data_attr_storage_resolve_v1("compiler.ast", view, "op", [sdn_field_hint,
    layout_rule(view + ".op", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Hint, "direct", false, sdn_at(32))], "direct")
expect(ambiguous.unwrap_err().kind == DataSchemaErrorKindV1.AmbiguousRule).to_equal(true)
step("Verify SDN site and module rows feed the same resolver")
val sdn = "data_policy:\n    rules:\n        op_column:\n            site: \"compiler.ast.BinaryExprView.op\"\n            layout: \"column\"\n            pin: true\n        ast_direct:\n            module: \"compiler.ast\"\n            layout: \"direct\"\n"
val rows = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "compiler.ast").unwrap()
expect(data_attr_storage_resolve_v1("compiler.ast", view, "op", rows, "direct").unwrap().choice).to_equal("column")
expect(data_attr_storage_resolve_v1("compiler.ast", view, "left", rows, "direct").unwrap().choice).to_equal("direct")
expect(data_attr_storage_resolve_v1("compiler.ast", view, "left", rows, "direct").unwrap().from_default).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-01`
- `REQ-ATTR-04`
- `REQ-ATTR-02`
- `REQ-ATTR-03`
- `REQ-ATTR-05`
- `REQ-ATTR-06`
- `REQ-ATTR-07`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `076653febfbf9dbfc5e770742f1738d0f2d45462c8d2b8963810631f0de9279c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `076653febfbf9dbfc5e770742f1738d0f2d45462c8d2b8963810631f0de9279c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `076653febfbf9dbfc5e770742f1738d0f2d45462c8d2b8963810631f0de9279c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/data/data_schema_resolver_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/data_schema_resolver_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/data/data_schema_resolver_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
