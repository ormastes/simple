# resolved_data_policy_mcdc_spec

> The resolved data-policy envelope binds a physical layout plan or a collection

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# resolved_data_policy_mcdc_spec

The resolved data-policy envelope binds a physical layout plan or a collection

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The resolved data-policy envelope binds a physical layout plan or a collection
decision to the resolved rule choice, the schema digest and the rule provenance, and
refuses a plan that contradicts an explicit choice. Readers are compiler authors who
consume the envelope instead of re-reading rules.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.spl
## Compatibility and limitations
The envelope adds no planner; it only validates and digests what the family owner
produced, so it never invents a layout or an algorithm.
## Verification guidance and troubleshooting
A RED well-formedness scenario names the field that was damaged; a RED digest scenario
means provenance leaked into the semantic digest.

## Scenarios

### Owner tokens

#### names every layout kind and collection algorithm

- Ask for the token of each layout kind and each collection algorithm
- Verify the tokens match the rule vocabulary
   - Expected: resolved_layout_token_v1(pair.0) equals `pair.1`
   - Expected: resolved_collection_token_v1(pair.0) equals `pair.1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Ask for the token of each layout kind and each collection algorithm")
val layouts = [(StorageLayoutKind.AoS, "aos"), (StorageLayoutKind.SoA, "soa"), (StorageLayoutKind.AoSoA, "aosoa"),
    (StorageLayoutKind.Grouped, "grouped"), (StorageLayoutKind.Tiled, "tiled"), (StorageLayoutKind.Packed, "packed"),
    (StorageLayoutKind.FactoredIndex, "factored_index"), (StorageLayoutKind.ExternalFixed, "external_fixed")]
val algorithms = [(CollectionPlanAlgorithm.Original, "original"), (CollectionPlanAlgorithm.Linear, "linear"),
    (CollectionPlanAlgorithm.Hash, "hash"), (CollectionPlanAlgorithm.Ordered, "ordered")]
step("Verify the tokens match the rule vocabulary")
for pair in layouts:
    expect(resolved_layout_token_v1(pair.0)).to_equal(pair.1)
for pair in algorithms:
    expect(resolved_collection_token_v1(pair.0)).to_equal(pair.1)
```

</details>

### Layout envelope

#### refuses a missing subject, a bad schema digest, a collection choice and a malformed plan

- Compose with each wrong input
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Compose with each wrong input")
val no_subject = resolved_data_policy_layout_v1("", digest("1"), layout_choice("soa"), soa_plan())
val short_digest = resolved_data_policy_layout_v1("s", "abc", layout_choice("soa"), soa_plan())
val wrong_kind = resolved_data_policy_layout_v1("s", digest("1"), collection_choice("hash"), soa_plan())
val bad_plan = storage_layout_plan_v1(41, StorageLayoutKind.SoA, 4, 8, false, StorageConversionPolicy.OnDemand, "policy-h", "rule")
val malformed = resolved_data_policy_layout_v1("s", digest("1"), layout_choice("soa"), bad_plan)
val contradicts = resolved_data_policy_layout_v1("s", digest("1"), layout_choice("aos"), soa_plan())
step("Verify each message")
expect(no_subject.unwrap_err()).to_contain("subject")
expect(short_digest.unwrap_err()).to_contain("64-hex")
expect(wrong_kind.unwrap_err()).to_contain("not a layout policy")
expect(malformed.unwrap_err()).to_contain("not well formed")
expect(contradicts.unwrap_err()).to_contain("contradicts")
```

</details>

#### keeps provenance out of the semantic digest and sorts the receipt

- Compose the same choice from two provenance sets in opposite order and from different paths
- Verify equal receipts for equal sets, equal identity, and a schema change that forks identity
   - Expected: resolved_provenance_receipt_v1(forward) equals `resolved_provenance_receipt_v1(backward))  # oracle: order of rules does not ... (full value in folded executable source)`
   - Expected: a.resolved_policy_digest equals `b.resolved_policy_digest`
   - Expected: a.provenance_receipt_digest.len() equals `64)  # oracle: SHA-256 lower hex`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Compose the same choice from two provenance sets in opposite order and from different paths")
val first = data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast.Node", DataRuleSpecificityV1.ExactSite,
    DataRuleStrengthV1.Hint, "soa", false, prov("a.sdn", 1))
val second = data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast.Node", DataRuleSpecificityV1.Module,
    DataRuleStrengthV1.Hint, "soa", false, prov("b.sdn", 2))
val forward = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [first, second], "auto").unwrap()
val backward = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [second, first], "auto").unwrap()
val a = resolved_data_policy_layout_v1("compiler.ast.Node", digest("1"), forward, soa_plan()).unwrap()
val b = resolved_data_policy_layout_v1("compiler.ast.Node", digest("1"), backward, soa_plan()).unwrap()
val other_schema = resolved_data_policy_layout_v1("compiler.ast.Node", digest("2"), forward, soa_plan()).unwrap()
step("Verify equal receipts for equal sets, equal identity, and a schema change that forks identity")
expect(resolved_provenance_receipt_v1(forward)).to_equal(resolved_provenance_receipt_v1(backward))  # oracle: order of rules does not change the receipt
expect(a.resolved_policy_digest).to_equal(b.resolved_policy_digest)
expect(a.resolved_policy_digest).to_not_equal(other_schema.resolved_policy_digest)
expect(a.provenance_receipt_digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
```

</details>

#### sorts provenance entries that arrive in descending order

- Build a receipt from three provenances given from the highest path to the lowest
- Verify the receipt does not depend on the order
   - Expected: resolved_provenance_receipt_v1(descending) equals `resolved_provenance_receipt_v1(ascending))  # oracle: entries are sorted befo... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Build a receipt from three provenances given from the highest path to the lowest")
val base = layout_choice("soa")
var descending = base
descending.provenances = [prov("c.sdn", 3), prov("b.sdn", 2), prov("a.sdn", 1)]
var ascending = base
ascending.provenances = [prov("a.sdn", 1), prov("b.sdn", 2), prov("c.sdn", 3)]
step("Verify the receipt does not depend on the order")
expect(resolved_provenance_receipt_v1(descending)).to_equal(resolved_provenance_receipt_v1(ascending))  # oracle: entries are sorted before hashing
```

</details>

### Collection envelope

#### refuses a missing subject, a bad digest, a layout choice and a contradicting decision

- Compose with each wrong input
- Verify each message and that auto admits any decision


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Compose with each wrong input")
val no_subject = resolved_data_policy_collection_v1("", digest("1"), collection_choice("hash"), hash_decision())
val short_digest = resolved_data_policy_collection_v1("s", "abc", collection_choice("hash"), hash_decision())
val wrong_kind = resolved_data_policy_collection_v1("s", digest("1"), layout_choice("soa"), hash_decision())
val contradicts = resolved_data_policy_collection_v1("s", digest("1"), collection_choice("linear"), hash_decision())
val auto = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [], "auto").unwrap()
val admitted = resolved_data_policy_collection_v1("s", digest("1"), auto, hash_decision())
step("Verify each message and that auto admits any decision")
expect(no_subject.unwrap_err()).to_contain("subject")
expect(short_digest.unwrap_err()).to_contain("64-hex")
expect(wrong_kind.unwrap_err()).to_contain("not a collection policy")
expect(contradicts.unwrap_err()).to_contain("contradicts")
expect(admitted.is_ok()).to_be(true)
```

</details>

### Envelope well-formedness

#### accepts a freshly composed layout and collection envelope

- Check both envelopes
- Verify both are well formed


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Check both envelopes")
step("Verify both are well formed")
expect(resolved_data_policy_well_formed_v1(layout_policy())).to_be(true)
expect(resolved_data_policy_well_formed_v1(collection_policy())).to_be(true)
```

</details>

#### rejects each damaged field

- Damage the contract version, subject, three digests and the kind pairing, one at a time
- Verify every one is rejected


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Damage the contract version, subject, three digests and the kind pairing, one at a time")
var version = layout_policy()
version.contract_version = 2
var subject = layout_policy()
subject.subject = ""
var schema = layout_policy()
schema.schema_digest = "abc"
var resolved = layout_policy()
resolved.resolved_policy_digest = "abc"
var receipt = layout_policy()
receipt.provenance_receipt_digest = "abc"
var kind = layout_policy()
kind.policy_kind = DataPolicyKindV1.Collection
step("Verify every one is rejected")
for policy in [version, subject, schema, resolved, receipt, kind]:
    expect(resolved_data_policy_well_formed_v1(policy)).to_be(false)
```

</details>

#### rejects a slot that does not match the policy kind

- Remove the layout slot, add a collection slot to a layout, remove the collection slot, add a layout slot to a collection, and break the plan
- Verify every one is rejected


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Remove the layout slot, add a collection slot to a layout, remove the collection slot, add a layout slot to a collection, and break the plan")
var no_layout = layout_policy()
no_layout.layout = None
var layout_with_collection = layout_policy()
layout_with_collection.collection = Some(hash_decision())
var no_collection = collection_policy()
no_collection.collection = None
var collection_with_layout = collection_policy()
collection_with_layout.layout = Some(soa_plan())
var broken_plan = layout_policy()
broken_plan.layout = Some(storage_layout_plan_v1(41, StorageLayoutKind.SoA, 4, 8, false, StorageConversionPolicy.OnDemand, "policy-h", "rule"))
step("Verify every one is rejected")
for policy in [no_layout, layout_with_collection, no_collection, collection_with_layout, broken_plan]:
    expect(resolved_data_policy_well_formed_v1(policy)).to_be(false)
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

- `REQ-ATTR-05`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f474c315f219a6a6e0351187ce749e2c15ee785c3a10305e94b13988872c7b79`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f474c315f219a6a6e0351187ce749e2c15ee785c3a10305e94b13988872c7b79`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f474c315f219a6a6e0351187ce749e2c15ee785c3a10305e94b13988872c7b79`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **94/100**; effective score: **94/100**; blockers: **0**.

SSpec documentization score: 94/100
source: 01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
doc/06_spec/01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/35.semantics/coverage/resolved_data_policy_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
