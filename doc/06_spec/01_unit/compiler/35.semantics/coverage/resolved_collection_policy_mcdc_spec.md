# resolved_collection_policy_mcdc_spec

> ResolvedCollectionPolicyV1 is the immutable record per collection creation origin

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# resolved_collection_policy_mcdc_spec

ResolvedCollectionPolicyV1 is the immutable record per collection creation origin

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
ResolvedCollectionPolicyV1 is the immutable record per collection creation origin
that both the source @collection_algorithm attribute and an SDN rule lower to. This
spec pins every refusal of the record builder, the source-attribute binding and the
rule-to-origin matching. Readers are compiler authors consuming the record.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.spl
## Compatibility and limitations
The record carries rule-level provenance only; constraint semantics belong to the adapter.
## Verification guidance and troubleshooting
A RED refusal scenario names the argument that stopped being validated; a RED rule
matching scenario names the specificity level whose subject test changed.

## Scenarios

### Resolved collection policy builder

#### refuses an origin without an id

- Build a policy for an origin whose id is empty
- Verify the origin message
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Build a policy for an origin whose id is empty")
val outcome = resolved_collection_policy_v1(origin(""), auto_choice(), all_three(), [], [], "next_instance", "")
step("Verify the origin message")
expect(outcome.unwrap_err()).to_contain("creation origin")
```

</details>

#### refuses a choice of the wrong policy kind

- Offer a layout choice
- Verify the kind message
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Offer a layout choice")
val layout_rule = data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast", DataRuleSpecificityV1.Module,
    DataRuleStrengthV1.Hint, "soa", false, prov())
val layout = data_policy_resolve_rules_v1(DataPolicyKindV1.Layout, [layout_rule], "auto").unwrap()
val outcome = resolved_collection_policy_v1(origin("o"), layout, all_three(), [], [], "next_instance", "")
step("Verify the kind message")
expect(outcome.unwrap_err()).to_contain("not a collection policy")
```

</details>

#### refuses an empty or duplicated representation list

- Offer no representation and a repeated one
- Verify both refusals
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Offer no representation and a repeated one")
val none = resolved_collection_policy_v1(origin("o"), auto_choice(), [], [], [], "next_instance", "")
val twice = resolved_collection_policy_v1(origin("o"), auto_choice(),
    [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Linear], [], [], "next_instance", "")
step("Verify both refusals")
expect(none.unwrap_err()).to_contain("no allowed")
expect(twice.unwrap_err()).to_contain("listed twice")
```

</details>

#### admits a pin only inside the allowed representations

- Pin hash while only linear and ordered are allowed, then while hash is allowed
- Verify only the second is built
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Pin hash while only linear and ordered are allowed, then while hash is allowed")
val outside = resolved_collection_policy_v1(origin("o"), choice_of("hash"),
    [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Ordered], [], [], "next_instance", "")
val inside = resolved_collection_policy_v1(origin("o"), choice_of("hash"), all_three(), [], [], "next_instance", "")
step("Verify only the second is built")
expect(outside.unwrap_err()).to_contain("not an allowed representation")
expect(inside.is_ok()).to_be(true)
```

</details>

#### accepts exactly the six switch policies

- Offer each valid mode and two invalid ones
- Verify the invalid ones are refused
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Offer each valid mode and two invalid ones")
for mode in ["report_only", "next_build", "next_instance", "new_snapshot", "exclusive_live", "shared_safe_point"]:
    expect(resolved_collection_switch_policy_valid_v1(mode)).to_be(true)
    expect(resolved_collection_policy_v1(origin("o"), auto_choice(), all_three(), [], [], mode, "").is_ok()).to_be(true)
step("Verify the invalid ones are refused")
expect(resolved_collection_switch_policy_valid_v1("whenever")).to_be(false)
expect(resolved_collection_switch_policy_valid_v1("")).to_be(false)
expect(resolved_collection_policy_v1(origin("o"), auto_choice(), all_three(), [], [], "whenever", "").unwrap_err()).to_contain("unknown switch policy")
```

</details>

#### sorts constraints and hints and refuses duplicates

- Build with unsorted constraints and hints, then with a repeated constraint and a repeated hint
- Verify the order, the layout reference and the refusals
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: built.hard_constraints equals `["a", "b"])  # oracle: constraints are stored sorted`
   - Expected: built.workload_hints equals `["x=1", "y=1"]`
   - Expected: built.layout_policy_ref equals `layout-ref`
   - Expected: built.canonical_policy_digest.len() equals `64)  # oracle: SHA-256 lower hex`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-05
step("Build with unsorted constraints and hints, then with a repeated constraint and a repeated hint")
val built = resolved_collection_policy_v1(origin("o"), auto_choice(), all_three(), ["b", "a"], ["y=1", "x=1"], "next_instance", "layout-ref").unwrap()
val dup_constraint = resolved_collection_policy_v1(origin("o"), auto_choice(), all_three(), ["a", "a"], [], "next_instance", "")
val dup_hint = resolved_collection_policy_v1(origin("o"), auto_choice(), all_three(), [], ["x=1", "x=1"], "next_instance", "")
step("Verify the order, the layout reference and the refusals")
expect(built.hard_constraints).to_equal(["a", "b"])  # oracle: constraints are stored sorted
expect(built.workload_hints).to_equal(["x=1", "y=1"])
expect(built.layout_policy_ref).to_equal("layout-ref")
expect(built.canonical_policy_digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
expect(dup_constraint.unwrap_err()).to_contain("hard constraint")
expect(dup_hint.unwrap_err()).to_contain("workload hint")
```

</details>

### Source attribute binding

#### turns a pin into one exact-site rule and auto into none

- Bind each algorithm name at a parser site
- Verify the rule counts
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: auto.len() equals `0)  # oracle: auto states no preference`
   - Expected: linear.len() equals `1`
   - Expected: hash.len() equals `1`
   - Expected: ordered.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Bind each algorithm name at a parser site")
val auto = collection_source_rules_v1("ast://m#s#1", "auto", "a.spl", 4, "m").unwrap()
val linear = collection_source_rules_v1("ast://m#s#1", "linear", "a.spl", 4, "m").unwrap()
val hash = collection_source_rules_v1("ast://m#s#1", "hash", "a.spl", 4, "m").unwrap()
val ordered = collection_source_rules_v1("ast://m#s#1", "ordered", "a.spl", 4, "m").unwrap()
step("Verify the rule counts")
expect(auto.len()).to_equal(0)  # oracle: auto states no preference
expect(linear.len()).to_equal(1)
expect(hash.len()).to_equal(1)
expect(ordered.len()).to_equal(1)
```

</details>

#### refuses an unknown algorithm or a site that is not a parser site

- Bind an unknown algorithm and a plain site name
- Verify both messages
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Bind an unknown algorithm and a plain site name")
val unknown = collection_source_rules_v1("ast://m#s#1", "btree", "a.spl", 4, "m")
val plain = collection_source_rules_v1("symbols", "hash", "a.spl", 4, "m")
step("Verify both messages")
expect(unknown.unwrap_err()).to_contain("unknown collection algorithm")
expect(plain.unwrap_err()).to_contain("not a parser site ID")
```

</details>

### Rule matching for one creation origin

#### applies exact-site, module and project rules and never owning-type rules

- Resolve against a rule of each specificity that names this origin
- Verify the chosen representation and that the owning-type rule was ignored
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: exact.choice.choice equals `hash`
   - Expected: module.choice.choice equals `linear`
   - Expected: project.choice.choice equals `ordered`
   - Expected: owning.choice.choice equals `"auto")  # oracle: no owning-type collection subject is defined`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Resolve against a rule of each specificity that names this origin")
val o = origin("o")
val exact = resolved_collection_policy_for_site_v1(o, [rule("ast://compiler/resolve#symbols#1", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "hash")], "next_instance").unwrap()
val module = resolved_collection_policy_for_site_v1(o, [rule("compiler.resolve", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "linear")], "next_instance").unwrap()
val project = resolved_collection_policy_for_site_v1(o, [rule("", DataRuleSpecificityV1.ProjectDefault, DataRuleStrengthV1.Hint, "ordered")], "next_instance").unwrap()
val owning = resolved_collection_policy_for_site_v1(o, [rule("resolve", DataRuleSpecificityV1.OwningType, DataRuleStrengthV1.Pin, "hash")], "next_instance").unwrap()
step("Verify the chosen representation and that the owning-type rule was ignored")
expect(exact.choice.choice).to_equal("hash")
expect(module.choice.choice).to_equal("linear")
expect(project.choice.choice).to_equal("ordered")
expect(owning.choice.choice).to_equal("auto")  # oracle: no owning-type collection subject is defined
```

</details>

#### ignores rules for other sites and modules

- Resolve against rules whose subjects name another site and another module
- Verify both resolve to auto
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: other_site.choice.choice equals `auto`
   - Expected: other_module.choice.choice equals `auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Resolve against rules whose subjects name another site and another module")
val o = origin("o")
val other_site = resolved_collection_policy_for_site_v1(o, [rule("ast://other#1", DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "hash")], "next_instance").unwrap()
val other_module = resolved_collection_policy_for_site_v1(o, [rule("other.module", DataRuleSpecificityV1.Module, DataRuleStrengthV1.Pin, "hash")], "next_instance").unwrap()
step("Verify both resolve to auto")
expect(other_site.choice.choice).to_equal("auto")
expect(other_module.choice.choice).to_equal("auto")
```

</details>

#### returns the resolver message when pins conflict

- Resolve against two exact-site pins that disagree
- Verify an error is returned
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-04
step("Resolve against two exact-site pins that disagree")
val site = "ast://compiler/resolve#symbols#1"
val outcome = resolved_collection_policy_for_site_v1(origin("o"), [
    rule(site, DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "hash"),
    rule(site, DataRuleSpecificityV1.ExactSite, DataRuleStrengthV1.Pin, "linear")], "next_instance")
step("Verify an error is returned")
expect(outcome.is_err()).to_be(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-05`
- `REQ-PSC-001`
- `REQ-ATTR-04`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f1c0ac15ce2ef96ec14d648de72f35b0f81fdec5192431f4a7b790b03c4d0706`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f1c0ac15ce2ef96ec14d648de72f35b0f81fdec5192431f4a7b790b03c4d0706`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f1c0ac15ce2ef96ec14d648de72f35b0f81fdec5192431f4a7b790b03c4d0706`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/35.semantics/coverage/resolved_collection_policy_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
