# data_schema_resolver_mcdc_spec

> The data-schema resolver canonicalises attribute declarations (type aliases, generic

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_schema_resolver_mcdc_spec

The data-schema resolver canonicalises attribute declarations (type aliases, generic

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The data-schema resolver canonicalises attribute declarations (type aliases, generic
arguments, requiredness), reads declarations and policy rules from SDN documents, and
resolves a storage choice per attribute by rule precedence. This spec pins the
refusals the resolver specs for the happy paths do not reach: alias tables, declaration
shape, malformed SDN rows and rule chains. Readers are compiler authors who edit the
data-policy configuration.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl
## Compatibility and limitations
A non-text tree or view is not asserted: on the interpreter seed the `continue` inside the
`val tree = match ...` arm is not honoured and the next line fails on nil (filed in the
lane report). Every SDN refusal here names its key; wording that carries a source line is matched by
the key fragment only, since line numbers move with the fixture.
## Verification guidance and troubleshooting
A RED scenario prints the first diagnostic; the key it names is the field that stopped
being validated.

## Scenarios

### Type aliases

#### refuses malformed, ambiguous and cyclic alias tables

- Check tables with an empty name, a generic target, two targets and cycles
- Verify the refusals and the accepted chain


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Check tables with an empty name, a generic target, two targets and cycles")
val empty = data_alias_table_check_v1([alias("", "x")])
val empty_target = data_alias_table_check_v1([alias("a", "")])
val generic_alias = data_alias_table_check_v1([alias("a<b>", "x")])
val generic_target = data_alias_table_check_v1([alias("a", "x<y>")])
val two = data_alias_table_check_v1([alias("a", "x"), alias("a", "y")])
val self_loop = data_alias_table_check_v1([alias("a", "a")])
val long_cycle = data_alias_table_check_v1([alias("a", "b"), alias("b", "c"), alias("c", "a")])
val fine = data_alias_table_check_v1([alias("a", "b"), alias("b", "c")])
step("Verify the refusals and the accepted chain")
expect(empty.unwrap_err()).to_contain("two nominal types")
expect(empty_target.unwrap_err()).to_contain("two nominal types")
expect(generic_alias.unwrap_err()).to_contain("two nominal types")
expect(generic_target.unwrap_err()).to_contain("two nominal types")
expect(two.unwrap_err()).to_contain("two targets")
expect(self_loop.unwrap_err()).to_contain("cycle")
expect(long_cycle.unwrap_err()).to_contain("cycle")
expect(fine.is_ok()).to_be(true)
```

</details>

#### resolves alias chains and canonicalises generic types

- Resolve a chain, an unknown name, a cyclic table and a generic type
- Verify the canonical forms and that a cyclic table still terminates
   - Expected: chain equals `c`
   - Expected: unknown equals `z`
   - Expected: plain equals `i64`
   - Expected: generic equals `"Dict<text,v>")  # oracle: arguments are canonicalised one by one`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Resolve a chain, an unknown name, a cyclic table and a generic type")
val chain = data_resolve_alias_v1("a", [alias("a", "b"), alias("b", "c")])
val unknown = data_resolve_alias_v1("z", [alias("a", "b")])
val looped = data_resolve_alias_v1("a", [alias("a", "b"), alias("b", "a")])
val plain = data_type_canonical_v1(data_type_ref_v1("i64", []), [])
val generic = data_type_canonical_v1(data_type_ref_v1("Dict", ["k", "v"]), [alias("k", "text")])
step("Verify the canonical forms and that a cyclic table still terminates")
expect(chain).to_equal("c")
expect(unknown).to_equal("z")
expect(looped.len()).to_be_greater_than(0)  # oracle: the step bound ends a cyclic walk
expect(plain).to_equal("i64")
expect(generic).to_equal("Dict<text,v>")  # oracle: arguments are canonicalised one by one
```

</details>

### Declaration shape

#### refuses an incomplete, generic-path, nested-argument or mis-defaulted declaration

- Resolve declarations with one broken field each
- Verify each is refused and the consistent one resolves


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Resolve declarations with one broken field each")
val authority = data_schema_authority_v1("t", ["o"])
val required = DataRequirednessV1.Required
val defaulted = DataRequirednessV1.Defaulted
val no_tree = data_schema_resolve_v1(authority, [decl_with("", "t.V", "a", "i64", [], required, "")], [])
val no_view = data_schema_resolve_v1(authority, [decl_with("t", "", "a", "i64", [], required, "")], [])
val no_name = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "", "i64", [], required, "")], [])
val no_type = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "", [], required, "")], [])
val generic_path = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "Dict<k>", [], required, "")], [])
val empty_arg = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "Dict", [""], required, "")], [])
val nested_arg = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "Dict", ["List<x>"], required, "")], [])
val no_default = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "i64", [], defaulted, "")], [])
val stray_default = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "i64", [], required, "3")], [])
val good = data_schema_resolve_v1(authority, [decl_with("t", "t.V", "a", "i64", [], defaulted, "3")], [])
step("Verify each is refused and the consistent one resolves")
for outcome in [no_tree, no_view, no_name, no_type]:
    expect(outcome.unwrap_err()[0].message).to_contain("incomplete attribute declaration")
expect(generic_path.unwrap_err()[0].message).to_contain("nominal")
expect(empty_arg.unwrap_err()[0].message).to_contain("flat nominal")
expect(nested_arg.unwrap_err()[0].message).to_contain("flat nominal")
expect(no_default.unwrap_err()[0].message).to_contain("no default")
expect(stray_default.unwrap_err()[0].message).to_contain("non-defaulted")
expect(good.is_ok()).to_be(true)
```

</details>

### Declarations from SDN

#### refuses broken documents and the removed profiles block

- Read unparsable text and a document with a profiles block
- Verify the messages


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read unparsable text and a document with a profiles block")
val broken = decl_error("data_policy: [unclosed")
val profiles = decl_error("data_policy:\n  profiles:\n    p: 1\n")
step("Verify the messages")
expect(broken).to_contain("SDN")
expect(profiles).to_contain("profiles")
```

</details>

#### reads a missing declarations table as empty and refuses a non-mapping one

- Read a document without declarations, with a scalar, and with a scalar declaration
- Verify the empty result and the refusals


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read a document without declarations, with a scalar, and with a scalar declaration")
val none = data_schema_decls_from_sdn_v1("data_policy:\n  rules:\n", "x.sdn", "o")
val scalar = decl_error("data_policy:\n  declarations: 3\n")
val scalar_decl = decl_error("data_policy:\n  declarations:\n    d: 3\n")
step("Verify the empty result and the refusals")
expect(none.is_ok()).to_be(true)
expect(scalar).to_contain("must be a mapping")
expect(scalar_decl).to_contain("must be a mapping")
```

</details>

#### refuses a declaration without tree, view or an attributes mapping

- Read declarations that lack tree, view, and a mapping of attributes
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read declarations that lack tree, view, and a mapping of attributes")
val no_tree = decl_error("data_policy:\n  declarations:\n    d:\n      view: \"t.V\"\n      attributes:\n        a:\n          type: \"i64\"\n")
val no_view = decl_error("data_policy:\n  declarations:\n    d:\n      tree: \"t\"\n      attributes:\n        a:\n          type: \"i64\"\n")
val no_attrs = decl_error("data_policy:\n  declarations:\n    d:\n      tree: \"t\"\n      view: \"t.V\"\n")
step("Verify each message")
expect(no_tree).to_contain("needs tree and view")
expect(no_view).to_contain("needs tree and view")
expect(no_attrs).to_contain("must be a mapping")
```

</details>

#### refuses each malformed attribute field

- Read attributes with one broken field each
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read attributes with one broken field each")
val scalar_attr = decl_error("data_policy:\n  declarations:\n    d:\n      tree: \"t\"\n      view: \"t.V\"\n      attributes:\n        a: 3\n")
val no_type = decl_error(sdn_attr("          required: true\n"))
val numeric_type = decl_error(sdn_attr("          type: 3\n"))
val args_scalar = decl_error(sdn_attr("          type: \"Dict\"\n          args: 3\n"))
val args_numbers = decl_error(sdn_attr("          type: \"Dict\"\n          args: [1]\n"))
val empty_default = decl_error(sdn_attr("          type: \"i64\"\n          default: \"\"\n"))
val dict_default = decl_error(sdn_attr("          type: \"i64\"\n          default:\n            x: 1\n"))
val required_text = decl_error(sdn_attr("          type: \"i64\"\n          required: \"yes\"\n"))
val both = decl_error(sdn_attr("          type: \"i64\"\n          required: true\n          default: 3\n"))
step("Verify each message")
expect(scalar_attr).to_contain("must be a mapping")
expect(no_type).to_contain("has no type")
expect(numeric_type).to_contain("must be text")
expect(args_scalar).to_contain("must be a list")
expect(args_numbers).to_contain("must hold text")
expect(empty_default).to_contain("is empty")
expect(dict_default).to_contain("must be a scalar")
expect(required_text).to_contain("true or false")
expect(both).to_contain("both required and defaulted")
```

</details>

#### reads numeric, boolean and text defaults and optional attributes

- Read an optional, a text default, a numeric default and a boolean default
- Verify the four declarations and their defaults
   - Expected: decls.len() equals `4`
   - Expected: decls[1].default_value equals `x`
   - Expected: decls[2].default_value equals `7`
   - Expected: decls[3].default_value equals `true`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read an optional, a text default, a numeric default and a boolean default")
val source = "data_policy:\n  declarations:\n    d:\n      tree: \"t\"\n      view: \"t.V\"\n      attributes:\n        a:\n          type: \"i64\"\n        b:\n          type: \"text\"\n          default: \"x\"\n        c:\n          type: \"i64\"\n          default: 7\n        e:\n          type: \"bool\"\n          default: true\n"
val decls = data_schema_decls_from_sdn_v1(source, "x.sdn", "o").unwrap()
step("Verify the four declarations and their defaults")
expect(decls.len()).to_equal(4)
expect(decls[1].default_value).to_equal("x")
expect(decls[2].default_value).to_equal("7")
expect(decls[3].default_value).to_equal("true")
```

</details>

### Policy rules from SDN

#### reads a missing rules table as empty and refuses a non-mapping one

- Read a document without rules and with a scalar rules value
- Verify the results


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read a document without rules and with a scalar rules value")
val none = data_policy_rules_from_sdn_v1("data_policy:\n  declarations:\n", "x.sdn", "o")
val scalar = rule_error("data_policy:\n  rules: 3\n")
step("Verify the results")
expect(none.is_ok()).to_be(true)
expect(scalar).to_contain("must be a mapping")
```

</details>

#### refuses rows with unsupported keys, wrong subjects or wrong choices

- Read rows with one defect each
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read rows with one defect each")
val scalar_row = rule_error("data_policy:\n  rules:\n    r: 3\n")
val unknown_key = rule_error(rule_row("      site: \"s\"\n      layout: \"column\"\n      selector: \"x\"\n"))
val no_subject = rule_error(rule_row("      layout: \"column\"\n"))
val two_subjects = rule_error(rule_row("      site: \"s\"\n      module: \"m\"\n      layout: \"column\"\n"))
val numeric_site = rule_error(rule_row("      site: 3\n      layout: \"column\"\n"))
val no_choice = rule_error(rule_row("      site: \"s\"\n"))
val both_choices = rule_error(rule_row("      site: \"s\"\n      layout: \"column\"\n      algorithm: \"hash\"\n"))
val pin_text = rule_error(rule_row("      site: \"s\"\n      layout: \"column\"\n      pin: \"yes\"\n"))
step("Verify each message")
expect(scalar_row).to_contain("must be a mapping")
expect(unknown_key).to_contain("not supported")
expect(no_subject).to_contain("exactly one of site")
expect(two_subjects).to_contain("exactly one of site")
expect(numeric_site).to_contain("must be text")
expect(no_choice).to_contain("exactly one of layout or algorithm")
expect(both_choices).to_contain("exactly one of layout or algorithm")
expect(pin_text).to_contain("true or false")
```

</details>

#### reads every subject kind, both choice kinds and pin strength

- Read rows for site, type, module and project subjects with layout and algorithm choices
- Verify four rules in name order with the expected strengths
   - Expected: rules.len() equals `4`
   - Expected: rules[0].subject equals `s`
   - Expected: rules[2].subject equals `m`
   - Expected: rules[3].subject equals `p`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Read rows for site, type, module and project subjects with layout and algorithm choices")
val source = "data_policy:\n  rules:\n    a:\n      site: \"s\"\n      layout: \"column\"\n      pin: true\n    b:\n      type: \"ty\"\n      layout: \"direct\"\n    c:\n      module: \"m\"\n      algorithm: \"hash\"\n    d:\n      project: \"p\"\n      algorithm: \"linear\"\n      pin: true\n"
val rules = data_policy_rules_from_sdn_v1(source, "x.sdn", "o").unwrap()
step("Verify four rules in name order with the expected strengths")
expect(rules.len()).to_equal(4)
expect(rules[0].subject).to_equal("s")
expect(rules[2].subject).to_equal("m")
expect(rules[3].subject).to_equal("p")
```

</details>

### Storage choice by subject chain

#### applies project, module, type and site rules to one attribute and ignores other kinds

- Resolve one attribute against rules at each level and a collection rule
- Verify the chosen token for each
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", project, "direct").unwrap().choice equals `column`
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", module, "direct").unwrap().choice equals `sparse_hash`
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", owning, "direct").unwrap().choice equals `column`
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", site, "direct").unwrap().choice equals `sparse_hash`
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", collection, "direct").unwrap().choice equals `"direct")  # oracle: a collection rule is not a layout rule`
   - Expected: data_attr_storage_resolve_v1("t", "t.V", "a", elsewhere, "direct").unwrap().choice equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Resolve one attribute against rules at each level and a collection rule")
val at = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "x.sdn", 1, "o")
val project = [data_policy_rule_v1(DataPolicyKindV1.Layout, "p", DataRuleSpecificityV1.ProjectDefault, DataRuleStrengthV1.Hint, "column", false, at)]
val module = [data_policy_rule_v1(DataPolicyKindV1.Layout, "t", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Hint, "sparse_hash", false, at)]
val owning = [data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "column", false, at)]
val site = [data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V.a", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "sparse_hash", false, at)]
val collection = [data_policy_rule_v1(DataPolicyKindV1.Collection, "t.V.a", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "hash", false, at)]
val elsewhere = [data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V.other", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "column", false, at)]
step("Verify the chosen token for each")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", project, "direct").unwrap().choice).to_equal("column")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", module, "direct").unwrap().choice).to_equal("sparse_hash")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", owning, "direct").unwrap().choice).to_equal("column")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", site, "direct").unwrap().choice).to_equal("sparse_hash")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", collection, "direct").unwrap().choice).to_equal("direct")  # oracle: a collection rule is not a layout rule
expect(data_attr_storage_resolve_v1("t", "t.V", "a", elsewhere, "direct").unwrap().choice).to_equal("direct")
```

</details>

#### refuses two build pins that disagree at the same level and a source pin that a build pin contradicts

- Resolve conflicting pins
- Verify all three are errors


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SCHEMA-05
step("Resolve conflicting pins")
val sdn = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "x.sdn", 1, "o")
val spl = data_decl_provenance_v1(DataDeclOriginV1.Spl, "a.spl", 1, "o")
val build_pair = [
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V.a", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "column", false, sdn),
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V.a", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "sparse_hash", false, sdn)]
val source_vs_build = [
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V.a", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "column", false, spl),
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "sparse_hash", false, sdn)]
val hint_pair = [
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "column", false, sdn),
    data_policy_rule_v1(DataPolicyKindV1.Layout, "t.V", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Hint, "sparse_hash", false, sdn)]
step("Verify all three are errors")
expect(data_attr_storage_resolve_v1("t", "t.V", "a", build_pair, "direct").is_err()).to_be(true)
expect(data_attr_storage_resolve_v1("t", "t.V", "a", source_vs_build, "direct").is_err()).to_be(true)
expect(data_attr_storage_resolve_v1("t", "t.V", "a", hint_pair, "direct").is_err()).to_be(true)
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

- Canonical SPipe generation for source `ec4bcc9567e4cc3ea768b9268940b230043e3a1bd1dd1545be8cca09891417ad`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ec4bcc9567e4cc3ea768b9268940b230043e3a1bd1dd1545be8cca09891417ad`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ec4bcc9567e4cc3ea768b9268940b230043e3a1bd1dd1545be8cca09891417ad`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **87/100**; effective score: **87/100**; blockers: **0**.

SSpec documentization score: 87/100
source: 01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=80
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/data/coverage/data_schema_resolver_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, traceability, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
