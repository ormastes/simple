# resolved_data_policy_spec

> The resolved data-policy envelope binds an existing physical plan to the rule

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# resolved_data_policy_spec

The resolved data-policy envelope binds an existing physical plan to the rule

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/resolved_data_policy_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The resolved data-policy envelope binds an existing physical plan to the rule
choice that selected it: a StorageLayoutPlanV1 for layout policies or a
CollectionPlanDecision for collection policies, under one versioned
policy-kind discriminator. Readers are planner authors who must not let a plan
contradict an explicit pin. Plan: doc/03_plan/compiler/data/
data_attributes_layout_containers_xray_2026-11-06.md (W0, sections 8.1, 8.5).
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/resolved_data_policy_spec.spl
## Compatibility and limitations
The family owners produce the plans; this envelope only validates and digests.
## Verification guidance and troubleshooting
A RED on the contradiction scenarios means an envelope admitted a plan that
an explicit pin forbids.

## Scenarios

### Resolved data policy envelope

#### composes a layout plan only when the resolved layout choice admits it

- Resolve a soa pin and bind the layout planner's plan to it
   - Expected: resolved_data_policy_well_formed_v1(policy) is true
   - Expected: policy.policy_kind == DataPolicyKindV1.Layout is true
   - Expected: policy.collection.is_some() is false
   - Expected: policy.resolved_policy_digest.len() equals `64)  # oracle: SHA-256 lower hex`
   - Expected: resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), aos, soa_plan()).is_err() is true
   - Expected: resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), auto, soa_plan()).is_ok() is true
   - Expected: resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), choice, bad_plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Resolve a soa pin and bind the layout planner's plan to it")
val choice = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule("soa")], "auto").unwrap()
val policy = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), choice, soa_plan()).unwrap()
expect(resolved_data_policy_well_formed_v1(policy)).to_equal(true)
expect(policy.policy_kind == DataPolicyKindV1.Layout).to_equal(true)
expect(policy.collection.is_some()).to_equal(false)
expect(policy.resolved_policy_digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
val aos = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule("aos")], "auto").unwrap()
expect(resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), aos, soa_plan()).is_err()).to_equal(true)
val auto = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [], "auto").unwrap()
expect(resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), auto, soa_plan()).is_ok()).to_equal(true)
val bad_plan = storage_layout_plan_v1(41, StorageLayoutKind.SoA, 4, 8, false, StorageConversionPolicy.OnDemand, "policy-h", "rule")
expect(resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), choice, bad_plan).is_err()).to_equal(true)
```

</details>

#### composes a CollectionPlan decision as the collection policy kind

- Resolve a hash hint and bind the CollectionPlan decision to it
   - Expected: resolved_data_policy_well_formed_v1(policy) is true
   - Expected: policy.layout.is_some() is false
   - Expected: resolved_data_policy_collection_v1("compiler.resolve.symbols", schema_d1(), mismatch, hash_decision()).is_err() is true
   - Expected: resolved_data_policy_collection_v1("compiler.resolve.symbols", schema_d1(), layout_choice, hash_decision()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Resolve a hash hint and bind the CollectionPlan decision to it")
val rule = data_policy_rule_v1(DataPolicyKindV1.Collection, "compiler.resolve.symbols", DataRuleSpecificityV1.ExactSite,
    DataRuleStrengthV1.Hint, "hash", false, prov())
val choice = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [rule], "auto").unwrap()
val policy = resolved_data_policy_collection_v1("compiler.resolve.symbols", schema_d1(), choice, hash_decision()).unwrap()
expect(resolved_data_policy_well_formed_v1(policy)).to_equal(true)
expect(policy.layout.is_some()).to_equal(false)
val linear = data_policy_rule_v1(DataPolicyKindV1.Collection, "compiler.resolve.symbols", DataRuleSpecificityV1.ExactSite,
    DataRuleStrengthV1.Hint, "linear", false, prov())
val mismatch = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [linear], "auto").unwrap()
expect(resolved_data_policy_collection_v1("compiler.resolve.symbols", schema_d1(), mismatch, hash_decision()).is_err()).to_equal(true)
# A choice of the wrong policy kind is rejected, never coerced.
val layout_choice = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule("soa")], "auto").unwrap()
expect(resolved_data_policy_collection_v1("compiler.resolve.symbols", schema_d1(), layout_choice, hash_decision()).is_err()).to_equal(true)
```

</details>

#### gives an equivalent source rule and SDN rule one policy digest and distinct provenance receipts

- Pin soa once in SPL source and once as an SDN rule row
- Bind the same layout plan to each resolved choice
- Verify the semantic digest matches and the provenance receipt tells the inputs apart
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: from_spl.resolved_policy_digest equals `from_sdn.resolved_policy_digest`
   - Expected: from_spl.provenance_receipt_digest == from_sdn.provenance_receipt_digest is false
   - Expected: resolved_data_policy_well_formed_v1(from_sdn) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Pin soa once in SPL source and once as an SDN rule row")
val spl_rule = data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast.BinaryNode", DataRuleSpecificityV1.ExactSite,
    DataRuleStrengthV1.Pin, "soa", false, data_decl_provenance_v1(DataDeclOriginV1.Spl, "src/compiler/ast.spl", 7, "compiler.ast"))
val sdn = "data_policy:\n    rules:\n        binary_layout:\n            site: \"compiler.ast.BinaryNode\"\n            layout: \"soa\"\n            pin: true\n"
val sdn_rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "compiler.ast").unwrap()
step("Bind the same layout plan to each resolved choice")
val from_spl = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(),
    data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [spl_rule], "auto").unwrap(), soa_plan()).unwrap()
val from_sdn = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(),
    data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, sdn_rules, "auto").unwrap(), soa_plan()).unwrap()
step("Verify the semantic digest matches and the provenance receipt tells the inputs apart")
expect(from_spl.resolved_policy_digest).to_equal(from_sdn.resolved_policy_digest)
expect(from_spl.provenance_receipt_digest == from_sdn.provenance_receipt_digest).to_equal(false)
expect(resolved_data_policy_well_formed_v1(from_sdn)).to_equal(true)
```

</details>

#### digests deterministically over kind, subject, schema digest and composed plan

- Build the same envelope twice, then vary the schema digest and the deciding rule
   - Expected: a.resolved_policy_digest equals `b.resolved_policy_digest`
   - Expected: a.resolved_policy_digest == c.resolved_policy_digest is false
   - Expected: resolved_data_policy_layout_v1("compiler.ast.BinaryNode", "d1", choice, soa_plan()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Build the same envelope twice, then vary the schema digest and the deciding rule")
val choice = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule("soa")], "auto").unwrap()
val a = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), choice, soa_plan()).unwrap()
val b = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d1(), choice, soa_plan()).unwrap()
val c = resolved_data_policy_layout_v1("compiler.ast.BinaryNode", schema_d2(), choice, soa_plan()).unwrap()
expect(a.resolved_policy_digest).to_equal(b.resolved_policy_digest)
expect(a.resolved_policy_digest == c.resolved_policy_digest).to_equal(false)
# A non-digest schema identity is rejected.
expect(resolved_data_policy_layout_v1("compiler.ast.BinaryNode", "d1", choice, soa_plan()).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-05`
- `REQ-ATTR-04`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9bc825f8864e1ffb8d6aee802449d9f3560719cc40905314e502d648d9353303`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9bc825f8864e1ffb8d6aee802449d9f3560719cc40905314e502d648d9353303`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9bc825f8864e1ffb8d6aee802449d9f3560719cc40905314e502d648d9353303`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/35.semantics/resolved_data_policy_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/resolved_data_policy_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/35.semantics/resolved_data_policy_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
