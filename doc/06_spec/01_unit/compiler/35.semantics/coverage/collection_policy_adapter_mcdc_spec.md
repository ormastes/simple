# collection_policy_adapter_mcdc_spec

> The collection policy adapter is the one place where a resolved collection policy

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_policy_adapter_mcdc_spec

The collection policy adapter is the one place where a resolved collection policy

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The collection policy adapter is the one place where a resolved collection policy
chooses the physical storage of an adaptive container: it decides, explains why
each candidate was or was not taken, and applies the decision to a text set, a map
or a set. Readers are compiler authors who depend on its fail-closed behaviour.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.spl
## Compatibility and limitations
The adapter cannot see key values when it decides; the ordered-key check happens at
apply time for maps. Hard constraints are never proved and always fail closed.
## Verification guidance and troubleshooting
A RED decision scenario prints the explain text; read the reason and the three
candidate rejections before touching the policy builder.

## Scenarios

### Collection policy decisions

#### refuses an unsupported contract version and a switch mode the containers cannot honour

- Decide for a policy with a future contract version and for next_build
- Verify both refusals
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide for a policy with a future contract version and for next_build")
var future = policy("hash", "next_instance", everything(), [])
future.contract_version = 2
val unsupported = collection_policy_decide_v1(future, roomy())
val build = collection_policy_decide_v1(policy("hash", "next_build", everything(), []), roomy())
step("Verify both refusals")
expect(unsupported.unwrap_err()).to_contain("not supported")
expect(build.unwrap_err()).to_contain("switch-policy-not-admitted")
```

</details>

#### fails closed on hard constraints, but only reports them in report_only mode

- Decide with an unproved hard constraint in report_only and in next_instance
- Verify a non-applied report and a rejection
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: report.reason equals `hard-constraint-evidence-unavailable`
   - Expected: report.recommended equals `CollectionPlanAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide with an unproved hard constraint in report_only and in next_instance")
val report = collection_policy_decide_v1(policy("hash", "report_only", everything(), ["abi:stable"]), roomy()).unwrap()
val live = collection_policy_decide_v1(policy("hash", "next_instance", everything(), ["abi:stable"]), roomy())
step("Verify a non-applied report and a rejection")
expect(report.applied).to_be(false)
expect(report.reason).to_equal("hard-constraint-evidence-unavailable")
expect(report.recommended).to_equal(CollectionPlanAlgorithm.Hash)
expect(live.unwrap_err()).to_contain("collection-policy-rejected")
```

</details>

#### keeps the container as it is for an original pin and for auto

- Decide for an original pin, for auto, and for auto over a policy that forbids a candidate
- Verify reasons and the refusals for restricted auto
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: original.reason equals `original-pinned`
   - Expected: auto.reason equals `auto-no-admitted-evidence`
   - Expected: no_hash_auto.reason equals `"auto-no-admitted-evidence")  # oracle: a no-hash container does not need has... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide for an original pin, for auto, and for auto over a policy that forbids a candidate")
val original = collection_policy_decide_v1(policy("original", "next_instance", everything(), []), roomy()).unwrap()
val auto = collection_policy_decide_v1(policy("auto", "next_instance", everything(), []), roomy()).unwrap()
val no_hash_auto = collection_policy_decide_v1(policy("auto", "next_instance", everything(), []), no_hash()).unwrap()
val restricted = collection_policy_decide_v1(policy("auto", "next_instance", [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Hash], []), roomy())
val no_linear = collection_policy_decide_v1(policy("auto", "next_instance", [CollectionPlanAlgorithm.Hash, CollectionPlanAlgorithm.Ordered], []), roomy())
val no_hash_allowed = collection_policy_decide_v1(policy("auto", "next_instance", [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Ordered], []), roomy())
step("Verify reasons and the refusals for restricted auto")
expect(original.reason).to_equal("original-pinned")
expect(original.applied).to_be(false)
expect(auto.reason).to_equal("auto-no-admitted-evidence")
expect(no_hash_auto.reason).to_equal("auto-no-admitted-evidence")  # oracle: a no-hash container does not need hash admitted
expect(restricted.unwrap_err()).to_contain("auto cannot restrict")
expect(no_linear.is_err()).to_be(true)
expect(no_hash_allowed.is_err()).to_be(true)
```

</details>

#### installs an explicit pin and explains every other candidate

- Decide for a linear, a hash and an ordered pin
- Verify the selection and the explain text
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: linear.selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: hash.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: ordered.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: hash.reason equals `explicit-pin`
   - Expected: hash.linear_rejection equals `not-selected-explicit-pin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide for a linear, a hash and an ordered pin")
val linear = collection_policy_decide_v1(policy("linear", "next_instance", everything(), []), roomy()).unwrap()
val hash = collection_policy_decide_v1(policy("hash", "exclusive_live", everything(), []), roomy()).unwrap()
val ordered = collection_policy_decide_v1(policy("ordered", "next_instance", everything(), []), roomy()).unwrap()
step("Verify the selection and the explain text")
expect(linear.selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(hash.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(ordered.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(hash.applied).to_be(true)
expect(hash.reason).to_equal("explicit-pin")
expect(hash.linear_rejection).to_equal("not-selected-explicit-pin")
expect(collection_policy_explain_v1(hash)).to_contain("selected=hash")
```

</details>

#### reports an explicit pin on report_only without applying it

- Decide for a hash pin in report_only mode
- Verify the recommendation is kept and nothing is selected
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: report.reason equals `report-only`
   - Expected: report.recommended equals `CollectionPlanAlgorithm.Hash`
   - Expected: report.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide for a hash pin in report_only mode")
val report = collection_policy_decide_v1(policy("hash", "report_only", everything(), []), roomy()).unwrap()
step("Verify the recommendation is kept and nothing is selected")
expect(report.reason).to_equal("report-only")
expect(report.recommended).to_equal(CollectionPlanAlgorithm.Hash)
expect(report.selected).to_equal(CollectionPlanAlgorithm.Original)
```

</details>

#### refuses or reports a pin the container profile cannot honour

- Decide for a hash pin on a no-hash profile in report_only and in next_instance
- Verify the rejection reason and the error
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: report.reason equals `report-only-rejected`
   - Expected: report.hash_rejection equals `hash-disabled-by-container-profile`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide for a hash pin on a no-hash profile in report_only and in next_instance")
val report = collection_policy_decide_v1(policy("hash", "report_only", everything(), []), no_hash()).unwrap()
val live = collection_policy_decide_v1(policy("hash", "next_instance", everything(), []), no_hash())
step("Verify the rejection reason and the error")
expect(report.reason).to_equal("report-only-rejected")
expect(report.hash_rejection).to_equal("hash-disabled-by-container-profile")
expect(live.unwrap_err()).to_contain("hash-disabled-by-container-profile")
```

</details>

#### reports a rejection for an allowed-list that omits a candidate

- Decide a linear pin while the policy allows only linear
- Verify the other candidates are explained as not allowed
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: only_linear.hash_rejection equals `not-allowed-by-policy`
   - Expected: only_linear.ordered_rejection equals `not-allowed-by-policy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide a linear pin while the policy allows only linear")
val only_linear = collection_policy_decide_v1(policy("linear", "next_instance", [CollectionPlanAlgorithm.Linear], []), roomy()).unwrap()
step("Verify the other candidates are explained as not allowed")
expect(only_linear.hash_rejection).to_equal("not-allowed-by-policy")
expect(only_linear.ordered_rejection).to_equal("not-allowed-by-policy")
```

</details>

#### explains a rejected linear candidate when another representation is pinned

- Pin hash while the policy allows only hash
- Verify the linear rejection is the policy reason, not the pin note
   - Expected: only_hash.linear_rejection equals `not-allowed-by-policy`
   - Expected: only_hash.ordered_rejection equals `not-allowed-by-policy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Pin hash while the policy allows only hash")
val only_hash = collection_policy_decide_v1(policy("hash", "next_instance", [CollectionPlanAlgorithm.Hash], []), roomy()).unwrap()
step("Verify the linear rejection is the policy reason, not the pin note")
expect(only_hash.linear_rejection).to_equal("not-allowed-by-policy")
expect(only_hash.ordered_rejection).to_equal("not-allowed-by-policy")
```

</details>

### Applying a decision to a container

#### leaves a container unchanged when the decision was not applied

- Apply a report-only decision to a text set, a map and a set
- Verify each is still auto
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: text_set.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: map.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`
   - Expected: set.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply a report-only decision to a text set, a map and a set")
val report = collection_policy_decide_v1(policy("hash", "report_only", everything(), []), roomy()).unwrap()
val text_set = collection_policy_apply_text_set_v1(AdaptiveTextSet.new(), report).unwrap()
val map = collection_policy_apply_map_v1(AdaptiveMap.new(), report).unwrap()
val set = collection_policy_apply_set_v1(AdaptiveSet.new(), report).unwrap()
step("Verify each is still auto")
expect(text_set.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(map.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
expect(set.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
```

</details>

#### applies each pin to an empty container

- Apply linear, hash and ordered pins to a text set, a map and a set
- Verify the attribute follows the pin: {name}
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: text_set.algorithm_attribute() equals `expected`
   - Expected: map.algorithm_attribute() equals `expected`
   - Expected: set.algorithm_attribute() equals `expected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply linear, hash and ordered pins to a text set, a map and a set")
for name in ["linear", "hash", "ordered"]:
    val decision = collection_policy_decide_v1(policy(name, "next_instance", everything(), []), roomy()).unwrap()
    val text_set = collection_policy_apply_text_set_v1(AdaptiveTextSet.new(), decision).unwrap()
    val map: AdaptiveMap<i64, i64> = collection_policy_apply_map_v1(AdaptiveMap.new(), decision).unwrap()
    val set: AdaptiveSet<i64> = collection_policy_apply_set_v1(AdaptiveSet.new(), decision).unwrap()
    step("Verify the attribute follows the pin: {name}")
    val expected = if name == "linear": AdaptiveSetAttribute.Linear else: (if name == "hash": AdaptiveSetAttribute.Hash else: AdaptiveSetAttribute.Ordered)
    expect(text_set.algorithm_attribute()).to_equal(expected)
    expect(map.algorithm_attribute()).to_equal(expected)
    expect(set.algorithm_attribute()).to_equal(expected)
```

</details>

#### keeps a populated container's storage under next_instance and rebuilds it under exclusive_live

- Apply a hash pin to a populated map under each mode
- Verify the refusal and the rebuild
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: rebuilt.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: rebuilt.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply a hash pin to a populated map under each mode")
var populated: AdaptiveMap<i64, i64> = AdaptiveMap.new()
populated.put(1, 1)
val next = collection_policy_decide_v1(policy("hash", "next_instance", everything(), []), roomy()).unwrap()
val live = collection_policy_decide_v1(policy("hash", "exclusive_live", everything(), []), roomy()).unwrap()
val refused = collection_policy_apply_map_v1(populated, next)
val rebuilt = collection_policy_apply_map_v1(populated, live).unwrap()
step("Verify the refusal and the rebuild")
expect(refused.unwrap_err()).to_contain("next-instance-not-live")
expect(rebuilt.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(rebuilt.len()).to_equal(1)
```

</details>

#### refuses a hash decision for a container whose own profile forbids hash

- Decide against a roomy profile and apply to a no-hash container
- Verify the apply helper errs instead of panicking
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Decide against a roomy profile and apply to a no-hash container")
val decision = collection_policy_decide_v1(policy("hash", "next_instance", everything(), []), roomy()).unwrap()
val denied: AdaptiveMap<i64, i64> = AdaptiveMap.with_profile(no_hash())
step("Verify the apply helper errs instead of panicking")
expect(collection_policy_apply_map_v1(denied, decision).unwrap_err()).to_contain("hash-disabled-by-container-profile")
```

</details>

#### refuses an ordered pin over a map that holds a key without native order

- Hold a NaN key and apply an ordered pin
- Verify the map apply helper names the key problem
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Hold a NaN key and apply an ordered pin")
var map: AdaptiveMap<f64, i64> = AdaptiveMap.new()
map.put(nan(), 1)
val decision = collection_policy_decide_v1(policy("ordered", "exclusive_live", everything(), []), roomy()).unwrap()
step("Verify the map apply helper names the key problem")
expect(collection_policy_apply_map_v1(map, decision).unwrap_err()).to_contain("key-without-native-order")
```

</details>

#### leaves the attribute on auto for an applied decision that selects the original

- Apply a hand-built decision that is marked applied but selects the original
- Verify the container is on auto
   - Expected: out.algorithm_attribute() equals `AdaptiveSetAttribute.Auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply a hand-built decision that is marked applied but selects the original")
val decision = CollectionPolicyAdapterDecisionV1(policy_digest: "d", switch_policy: "exclusive_live",
    recommended: CollectionPlanAlgorithm.Original, selected: CollectionPlanAlgorithm.Original, applied: true,
    reason: "hand-built", linear_rejection: "", hash_rejection: "", ordered_rejection: "")
val out = collection_policy_apply_text_set_v1(AdaptiveTextSet.new(), decision).unwrap()
step("Verify the container is on auto")
expect(out.algorithm_attribute()).to_equal(AdaptiveSetAttribute.Auto)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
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

- Canonical SPipe generation for source `1a27eafb43b09c9a16684607ebb2fc970dcf569e9beb8f06cdac61ff5e285b34`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1a27eafb43b09c9a16684607ebb2fc970dcf569e9beb8f06cdac61ff5e285b34`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1a27eafb43b09c9a16684607ebb2fc970dcf569e9beb8f06cdac61ff5e285b34`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_policy_adapter_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
