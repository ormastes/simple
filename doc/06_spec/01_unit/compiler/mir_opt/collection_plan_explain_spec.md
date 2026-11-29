# collection_plan_explain_spec

> Executable spec of the collection plan explanation renderer for the MIR

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_explain_spec

Executable spec of the collection plan explanation renderer for the MIR

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir_opt/collection_plan_explain_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the collection plan explanation renderer for the MIR
optimizer maintainers who own
`src/compiler/60.mir_opt/mir_opt/collection_plan_explain.spl` and the guarded selector
in `collection_plan_selection.spl`. The renderer turns a
`CollectionSelectionFacts` record and the selector's `CollectionPlanDecision`
into the text behind `simple optimize --explain-collection-plan`: the chosen
physical algorithm, the profile evidence, every rejected alternative with its
reason, the extra memory the choice adds, the memory budget, and the fallback
rule. The spec calls the real selector and the real renderer, so the text can
never describe a decision the selector did not make.

## Operator workflow
Run: `simple test test/01_unit/compiler/mir_opt/collection_plan_explain_spec.spl`
from the repository root. Fixtures start from `collection_plan_unproven_facts()`
(everything unproven) or `collection_explain_memory_facts()` (a safe set whose
bounds are Linear 0, Hash 64, Ordered 48 bytes) and flip one fact per scenario.

## Compatibility and limitations
Memory fields are upper bounds supplied by the proof owner for the supported
population, not profile p95 estimates, observed RSS, or evidence that the
chosen MIR ran. A value of -1 means unknown and renders as `unknown`; a value
below -1 is malformed and renders as `invalid`; a supplied zero stays a numeric
zero. The line "extra_memory_bytes=0" for an Original fallback describes added
optimizer memory only. Reviewing history: test-first commit `db0b7694c29`,
renderer `0428efd8edb`; an independent review corrected the admitted-workload
fixture to supply a linear memory bound so its size-rejection oracle survived
memory admission.

## Verification guidance and troubleshooting
A missing `selected=` or `reason=` line means the renderer stopped following the
selector. A wrong `rejected.*` line names the candidate whose rejection reason
was lost. `unknown` where a number is expected, or the reverse, means the
unknown, invalid and zero-byte cases were conflated. Profile counters must read
`unknown` whenever the profile is not admitted.

## Scenarios

### collection plan explanation uses the guarded selector result

#### reports admitted workload and the selected physical algorithm

- Admit a hot profile for a set whose hash bound fits the budget and run the selector
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Hash`
- Render the explanation for that decision


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Admit a hot profile for a set whose hash bound fits the budget and run the selector")
var facts = collection_plan_unproven_facts()
facts.collection_kind = "set"
facts.equality_pure = true
facts.duplicate_semantics_preserved = true
facts.order_insensitive = true
facts.mutation_epoch_stable = true
facts.key_hashable = true
facts.target_has_hash = true
facts.p0_correctness_ready = true
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.memory_budget_bytes = 64
facts.linear_extra_memory_bytes = 0
facts.hash_extra_memory_bytes = 64
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Hash)
step("Render the explanation for that decision")
val explanation = collection_plan_explain("ast://module/collection#1", "x86_64-v3", facts, decision)
expect(explanation).to_contain("selected=hash")
expect(explanation).to_contain("profile.status=admitted")
expect(explanation).to_contain("profile.size_p95=100")
expect(explanation).to_contain("rejected.linear=size-exceeds-linear-limit")
expect(explanation).to_contain("\nextra_memory_bytes=64\n")
expect(explanation).to_contain("\nmemory_budget=64\n")
```

</details>

#### reports a failed correctness gate without claiming profile evidence

- Run the selector on unproven facts with an ordered attribute and render the explanation
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Run the selector on unproven facts with an ordered attribute and render the explanation")
var facts = collection_plan_unproven_facts()
facts.collection_kind = "map"
facts.attribute = "ordered"
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val explanation = collection_plan_explain("ast://module/map#2", "generic", facts, decision)
expect(explanation).to_contain("reason=p0-correctness-gate")
expect(explanation).to_contain("profile.status=not-admitted")
expect(explanation).to_contain("rejected.linear=p0-correctness-gate")
expect(explanation).to_contain("rejected.ordered=p0-correctness-gate")
expect(explanation).to_contain("fallback=original-on-rejection")
```

</details>

#### reports candidate memory bounds and selects the fitting alternative

- Cap the budget at 48 bytes so Hash is rejected and Ordered fits, then render the bounds
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Cap the budget at 48 bytes so Hash is rejected and Ordered fits, then render the bounds")
var facts = collection_explain_memory_facts()
facts.memory_budget_bytes = 48
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
val report = collection_plan_explain("memory/alternative", "generic", facts, decision)
expect(report).to_contain("\nrejected.hash=memory-budget-exceeded\n")
expect(report).to_contain("\nextra_memory_bytes=48\n")
expect(report).to_contain("\nmemory_budget=48\n")
expect(report).to_contain("\ncandidate.hash.extra_memory_bytes=64\n")
expect(report).to_contain("\ncandidate.ordered.extra_memory_bytes=48\n")
```

</details>

#### keeps unknown candidate estimates distinct from zero-byte bounds

- Mark the hash estimate unknown while linear stays a supplied zero, then render both
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Mark the hash estimate unknown while linear stays a supplied zero, then render both")
var facts = collection_explain_memory_facts()
facts.hash_extra_memory_bytes = -1
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
val report = collection_plan_explain("memory/unknown", "generic", facts, decision)
expect(report).to_contain("\nrejected.hash=memory-estimate-unproven\n")
expect(report).to_contain("\ncandidate.hash.extra_memory_bytes=unknown\n")
expect(report).to_contain("\ncandidate.linear.extra_memory_bytes=0\n")
expect(report).to_contain("\nextra_memory_bytes=48\n")
```

</details>

#### reports zero extra allocation for original fallback without claiming a budget

- Remove the memory budget so the selector keeps Original, then render the fallback
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Remove the memory budget so the selector keeps Original, then render the fallback")
var facts = collection_explain_memory_facts()
facts.memory_budget_bytes = -1
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val report = collection_plan_explain("memory/no-budget", "generic", facts, decision)
expect(report).to_contain("\nreason=memory-budget-unproven\n")
expect(report).to_contain("\nmemory_budget=unknown\n")
expect(report).to_contain("\nextra_memory_bytes=0\n")
expect(report).to_contain("\nfallback=original-on-rejection\n")
```

</details>

#### labels malformed negative bounds as invalid rather than unknown

- Give the hash estimate a malformed value below -1 and render the rejection
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Give the hash estimate a malformed value below -1 and render the rejection")
var facts = collection_explain_memory_facts()
facts.hash_extra_memory_bytes = -2
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val report = collection_plan_explain("memory/invalid", "generic", facts, decision)
expect(report).to_contain("\nreason=invalid-memory-facts\n")
expect(report).to_contain("\ncandidate.hash.extra_memory_bytes=invalid\n")
```

</details>

#### renders admitted scalar profile counters without projecting effect facts

- Render hash probe and collision counters from an admitted profile
- Mark both counters unknown and render them again
- Withdraw profile admission and render the stale counters


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-006
step("Render hash probe and collision counters from an admitted profile")
var facts = collection_plan_unproven_facts()
facts.profile_admitted = true
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 7
val decision = collection_plan_select(facts)
val report = collection_plan_explain("profile/scalars", "generic", facts, decision)
expect(report).to_contain("\nprofile.hash_probes_p95=100\n")
expect(report).to_contain("\nprofile.hash_collisions_p95=7\n")
step("Mark both counters unknown and render them again")
facts.profile_hash_probes_p95 = -1
facts.profile_hash_collisions_p95 = -1
val unknown = collection_plan_explain("profile/unknown", "generic", facts, decision)
expect(unknown).to_contain("\nprofile.hash_probes_p95=unknown\n")
expect(unknown).to_contain("\nprofile.hash_collisions_p95=unknown\n")
step("Withdraw profile admission and render the stale counters")
facts.profile_admitted = false
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 7
val unadmitted = collection_plan_explain("profile/unadmitted", "generic", facts, decision)
expect(unadmitted).to_contain("\nprofile.hash_probes_p95=unknown\n")
expect(unadmitted).to_contain("\nprofile.hash_collisions_p95=unknown\n")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `97be923c0836efffb0945e71c383e498225c79faf47d5672942786a83f4c24fd`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `97be923c0836efffb0945e71c383e498225c79faf47d5672942786a83f4c24fd`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `97be923c0836efffb0945e71c383e498225c79faf47d5672942786a83f4c24fd`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/mir_opt/collection_plan_explain_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir_opt/collection_plan_explain_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir_opt/collection_plan_explain_spec.spl:73:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports admitted workload and the selected physical algorithm' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir_opt/collection_plan_explain_spec.spl:102:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports a failed correctness gate without claiming profile evidence' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir_opt/collection_plan_explain_spec.spl:117:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports candidate memory bounds and selects the fitting alternative' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir_opt/collection_plan_explain_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
