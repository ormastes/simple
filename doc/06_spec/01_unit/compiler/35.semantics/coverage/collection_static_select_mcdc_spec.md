# collection_static_select_mcdc_spec

> collection_static_select_{map,set}_v1 apply an SDN data_policy rule to a freshly

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_static_select_mcdc_spec

collection_static_select_{map,set}_v1 apply an SDN data_policy rule to a freshly

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
collection_static_select_{map,set}_v1 apply an SDN data_policy rule to a freshly
built adaptive container: off for an empty source, an error message for any
failure, and never a half-switched container. Readers are compiler authors who
wire per-site container selection.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.spl
## Compatibility and limitations
The rule loader reports only SDN diagnostics; the first failing stage decides the message.
## Verification guidance and troubleshooting
A RED off-by-default scenario means an empty SDN source started loading rules.

## Scenarios

### Static container selection from SDN rules

#### leaves a set untouched when the SDN source is empty

- Select with an empty source for a set
- Verify the attribute is still auto
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: out.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: map_out.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select with an empty source for a set")
val set: AdaptiveSet<i64> = AdaptiveSet.new()
val out = collection_static_select_set_v1(set, origin(), "", "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
val map: AdaptiveMap<i64, i64> = AdaptiveMap.new()
val map_out = collection_static_select_map_v1(map, origin(), "", "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
step("Verify the attribute is still auto")
expect(out.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(map_out.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
```

</details>

#### reports a malformed SDN document as an error message

- Select with text that is not an SDN mapping
- Verify an error with a non-empty message
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select with text that is not an SDN mapping")
val map: AdaptiveMap<i64, i64> = AdaptiveMap.new()
val outcome = collection_static_select_map_v1(map, origin(), "data_policy: [unclosed", "config/data_policy.sdn", "compiler.resolve", "next_instance")
step("Verify an error with a non-empty message")
expect(outcome.is_err()).to_be(true)
expect(outcome.unwrap_err().len()).to_be_greater_than(0)
```

</details>

#### reports an unknown switch policy from the resolved policy

- Select with a switch policy the policy record does not know
- Verify the policy error names the switch policy
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select with a switch policy the policy record does not know")
val map: AdaptiveMap<i64, i64> = AdaptiveMap.new()
val outcome = collection_static_select_map_v1(map, origin(), sdn_for("hash"), "config/data_policy.sdn", "compiler.resolve", "whenever")
step("Verify the policy error names the switch policy")
expect(outcome.unwrap_err()).to_contain("switch policy")
```

</details>

#### applies a pin to a map and a set when the switch policy admits it

- Select a hash pin for a map and an ordered pin for a set
- Verify the physical algorithm each container now uses
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: m.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: s.inner.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select a hash pin for a map and an ordered pin for a set")
val map: AdaptiveMap<i64, i64> = AdaptiveMap.new()
val set: AdaptiveSet<i64> = AdaptiveSet.new()
val m = collection_static_select_map_v1(map, origin(), sdn_for("hash"), "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
val s = collection_static_select_set_v1(set, origin(), sdn_for("ordered"), "config/data_policy.sdn", "compiler.resolve", "exclusive_live").unwrap()
step("Verify the physical algorithm each container now uses")
expect(m.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(s.inner.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
```

</details>

#### fails a set selection when the policy cannot be decided

- Select with a switch policy the adapter does not admit
- Verify the adapter refusal is returned
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select with a switch policy the adapter does not admit")
val set: AdaptiveSet<i64> = AdaptiveSet.new()
val outcome = collection_static_select_set_v1(set, origin(), sdn_for("hash"), "config/data_policy.sdn", "compiler.resolve", "next_build")
step("Verify the adapter refusal is returned")
expect(outcome.unwrap_err()).to_contain("switch-policy-not-admitted")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e2a9265847681cabb481a1c48f110f0a89554938e1a1ea8088a62f45be014d72`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e2a9265847681cabb481a1c48f110f0a89554938e1a1ea8088a62f45be014d72`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e2a9265847681cabb481a1c48f110f0a89554938e1a1ea8088a62f45be014d72`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_static_select_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
