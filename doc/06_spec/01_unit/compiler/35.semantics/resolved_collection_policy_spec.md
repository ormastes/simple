# resolved_collection_policy_spec

> ResolvedCollectionPolicyV1 is the collection row of the W1 data-policy

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# resolved_collection_policy_spec

ResolvedCollectionPolicyV1 is the collection row of the W1 data-policy

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/resolved_collection_policy_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
ResolvedCollectionPolicyV1 is the collection row of the W1 data-policy
envelope: one immutable record per collection creation origin that both the
source `@collection_algorithm` attribute and an SDN `data_policy.rules` row
lower to. Readers are compiler and adaptive-collection authors who consume the
record instead of re-reading attributes or configuration.
Plans: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md (W1),
doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md (5.1, C2).
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/resolved_collection_policy_spec.spl
## Compatibility and limitations
The record is built from an already resolved rule choice; parsing the site
label from source is C2 and the adaptive container adapter is W4.
## Verification guidance and troubleshooting
If the source/SDN digest scenario goes RED, provenance has leaked into the
canonical digest; provenance belongs in the separate provenance list.

## Scenarios

### Resolved collection policy

#### gives a source attribute and an equivalent SDN rule the same canonical digest

- Resolve a hash pin for the symbols map once from source and once from SDN
- Build the collection policy record for the same creation origin from each
- Verify the canonical digests match while each record keeps its own provenance
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: a.canonical_policy_digest equals `b.canonical_policy_digest`
   - Expected: a.canonical_policy_digest.len() equals `64)  # oracle: SHA-256 lower hex`
   - Expected: a.provenances[0].path equals `src/compiler/resolve.spl`
   - Expected: b.provenances[0].path equals `config/data_policy.sdn`
   - Expected: a.origin.origin_id equals `corigin-v1:77`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Resolve a hash pin for the symbols map once from source and once from SDN")
val from_source = rule_from(data_decl_provenance_v1(DataDeclOriginV1.Spl, "src/compiler/resolve.spl", 12, "compiler.resolve"), "hash")
val sdn = "data_policy:\n    rules:\n        symbol_map:\n            site: \"compiler.resolve.symbols\"\n            algorithm: \"hash\"\n            pin: true\n"
val rows = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "compiler.resolve").unwrap()
val from_sdn = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, rows, "auto").unwrap()
step("Build the collection policy record for the same creation origin from each")
val a = resolved_collection_policy_v1(symbols_origin(), from_source, all_three(), [], ["lookup=heavy"], "next_instance", "").unwrap()
val b = resolved_collection_policy_v1(symbols_origin(), from_sdn, all_three(), [], ["lookup=heavy"], "next_instance", "").unwrap()
step("Verify the canonical digests match while each record keeps its own provenance")
expect(a.canonical_policy_digest).to_equal(b.canonical_policy_digest)
expect(a.canonical_policy_digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
expect(a.provenances[0].path).to_equal("src/compiler/resolve.spl")
expect(b.provenances[0].path).to_equal("config/data_policy.sdn")
expect(a.origin.origin_id).to_equal("corigin-v1:77")
```

</details>

#### rejects a choice outside the allowed representations or of the wrong policy kind

- Pin ordered while only linear and hash are allowed
- Offer a layout choice, an unknown switching mode, an empty and a duplicated representation list
- Verify each record is refused and auto stays admissible
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: narrow.is_err() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), layout_choice, all_three(), [], [], "next_instance", "").is_err() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], [], "whenever", "").is_err() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), auto, [], [], [], "next_instance", "").is_err() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], [], "report_only", "").is_ok() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), auto, all_three(), ["no_ffi", "no_ffi"], [], "next_instance", "").is_err() is true
   - Expected: resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], ["lookup=heavy", "lookup=heavy"], "next_instance", "").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Pin ordered while only linear and hash are allowed")
val ordered = rule_from(data_decl_provenance_v1(DataDeclOriginV1.Sdn, "c.sdn", 3, "compiler.resolve"), "ordered")
val narrow = resolved_collection_policy_v1(symbols_origin(), ordered,
    [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Hash], [], [], "next_instance", "")
step("Offer a layout choice, an unknown switching mode, an empty and a duplicated representation list")
val layout_rule = data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast", DataRuleSpecificityV1.Module,
    DataRuleStrengthV1.Hint, "soa", false, data_decl_provenance_v1(DataDeclOriginV1.Spl, "a.spl", 1, "compiler.ast"))
val layout_choice = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule], "auto").unwrap()
val auto = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [], "auto").unwrap()
step("Verify each record is refused and auto stays admissible")
expect(narrow.is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), layout_choice, all_three(), [], [], "next_instance", "").is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], [], "whenever", "").is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto, [], [], [], "next_instance", "").is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto,
    [CollectionPlanAlgorithm.Hash, CollectionPlanAlgorithm.Hash], [], [], "next_instance", "").is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], [], "report_only", "").is_ok()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto, all_three(), ["no_ffi", "no_ffi"], [], "next_instance", "").is_err()).to_equal(true)
expect(resolved_collection_policy_v1(symbols_origin(), auto, all_three(), [], ["lookup=heavy", "lookup=heavy"], "next_instance", "").is_err()).to_equal(true)
```

</details>

#### changes the digest for a semantic edit and not for hint order

- Build records that differ only in hint order, and one with a different origin
- Verify hint order is canonicalized and a different origin is a different policy
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: a.canonical_policy_digest equals `b.canonical_policy_digest`
   - Expected: a.canonical_policy_digest == c.canonical_policy_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Build records that differ only in hint order, and one with a different origin")
val auto = data_policy_resolve_rules_v1(DataPolicyKindV1.Collection, [], "auto").unwrap()
val a = resolved_collection_policy_v1(symbols_origin(), auto, all_three(), ["no_ffi"], ["lookup=heavy", "update=rare"], "next_build", "").unwrap()
val b = resolved_collection_policy_v1(symbols_origin(), auto, all_three(), ["no_ffi"], ["update=rare", "lookup=heavy"], "next_build", "").unwrap()
var moved = symbols_origin()
moved.origin_id = "corigin-v1:78"
val c = resolved_collection_policy_v1(moved, auto, all_three(), ["no_ffi"], ["lookup=heavy", "update=rare"], "next_build", "").unwrap()
step("Verify hint order is canonicalized and a different origin is a different policy")
expect(a.canonical_policy_digest).to_equal(b.canonical_policy_digest)
expect(a.canonical_policy_digest == c.canonical_policy_digest).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-04`
- `REQ-ATTR-05`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4e8bedcb06e3f045b6d5cf7c9a7b28bdfc1d173be00487689ba4e80be13b39e3`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4e8bedcb06e3f045b6d5cf7c9a7b28bdfc1d173be00487689ba4e80be13b39e3`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4e8bedcb06e3f045b6d5cf7c9a7b28bdfc1d173be00487689ba4e80be13b39e3`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/35.semantics/resolved_collection_policy_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/resolved_collection_policy_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/35.semantics/resolved_collection_policy_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
