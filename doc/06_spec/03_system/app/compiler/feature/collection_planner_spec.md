# collection_planner_spec

> Acceptance slice of the collection planner guarded selector and its

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_planner_spec

Acceptance slice of the collection planner guarded selector and its

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/collection_planner_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Acceptance slice of the collection planner guarded selector and its
explanation report (requirements REQ-009 equality-key planning, REQ-010
profile-guided adaptation and REQ-011 plan explanation), written for the
collection-planner and MIR optimizer maintainers. Ten scenarios, CP-GUARD-01 to
CP-GUARD-10, call the production functions `collection_plan_select` and
`collection_plan_explain` on proof-owner fixtures and check the chosen
algorithm, the evidence class and the explanation lines: static facts that
contradict a hard size bound fall back to the original, an admitted profile
over its bound is refused, a small quiet workload at its exact bound stays
linear, an unadmitted profile is never cost evidence, an explicit hash attribute
cannot bypass semantic proofs or an unknown memory estimate, measured collisions
reject hash in favour of ordered, an over-budget hash candidate is explained,
admitted profile pressure cannot replace an absent memory budget, and a proved
zero extra-memory candidate fits a zero budget.
## Operator workflow
Run: bin/simple test test/03_system/app/compiler/feature/collection_planner_spec.spl
Each scenario prepares typed collection facts from one shared fixture, then
inspects the selected collection plan and the rendered report lines.
## Compatibility and limitations
This is a real selector and explanation integration slice, not the full
typed-collection, compiler and runtime feature. None of the scenarios execute
selected MIR or an indexed collection, so compiler invocation, MIR lowering,
runtime execution, engine parity and performance are not proven. CP-001-A
through CP-011-C in the system test plan remain the full acceptance list: typed
and missing-value semantics, five-engine parity, registry and cache identity,
generic collision behaviour, typed diagnostics, logical DAG validation, fusion
effects, join policies and actual plan execution. Memory values in the fixtures
are supplied proof-owner bounds on peak extra live bytes above the original,
not measured allocations or RSS, so the NFR-004 memory-regression target (peak RSS,
doc/02_requirements/nfr/collection_planner.md) is not measured here; the
explanation lines pin the reproducible-choice part of NFR-007. Unknown budget or candidate bounds reject
selection. The two reserved flows, compiling the same program in each engine and
comparing results and operation counts, are intentionally absent until real
production execution helpers exist.
## Verification guidance and troubleshooting
A scenario naming the original where an algorithm is expected means a proof
guard rejected a fact the fixture supplies; a report line that differs from the
quoted `reason=` or `rejected.` text means the explanation drifted from the
decision. The exact fixture of each scenario is visible in its facts: static
size, hard bound, profile percentiles, collision counts and the memory bounds
of the linear, hash and ordered candidates. When an admitted self-hosted
runner becomes available, regenerate the manual from this spec, keep the exact
outputs and artifact identities, and treat missing measurements as missing,
never as a pass.

## Scenarios

### collection planner guarded selection and explanation

#### CP-GUARD-01 rejects a static size contradicting its hard bound

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.evidence equals `none`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.static_size = 100
facts.profile_admitted = true
facts.profile_size_p95 = 2
facts.profile_lookups_p95 = 3
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.evidence).to_equal("none")
val report = collection_plan_explain("guard/static-bound", "generic", facts, decision)
expect(report).to_contain("selected=original\n")
expect(report).to_contain("reason=contradictory-size-bound\n")
expect(report).to_contain("fallback=original-on-rejection\n")
```

</details>

#### CP-GUARD-02 rejects an admitted profile exceeding its hard bound

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.evidence equals `none`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-010 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.profile_admitted = true
facts.profile_size_p95 = 3
facts.profile_lookups_p95 = 3
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.evidence).to_equal("none")
val report = collection_plan_explain("guard/profile-bound", "generic", facts, decision)
expect(report).to_contain("reason=contradictory-size-bound\n")
expect(report).to_contain("rejected.linear=not-evaluated\n")
expect(report).to_contain("rejected.hash=not-evaluated\n")
expect(report).to_contain("rejected.ordered=not-evaluated\n")
```

</details>

#### CP-GUARD-03 accepts a small quiet workload exactly at its bound

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
val facts = collection_guard_fixture()
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
val report = collection_plan_explain("guard/exact-bound", "generic", facts, decision)
expect(report).to_contain("selected=linear\n")
expect(report).to_contain("evidence=static\n")
expect(report).to_contain("reason=small-quiet-collection\n")
```

</details>

#### CP-GUARD-04 does not use an unadmitted profile as cost evidence

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: decision.evidence equals `static`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-010 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.profile_size_p95 = 1000
facts.profile_lookups_p95 = 10000
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(decision.evidence).to_equal("static")
val report = collection_plan_explain("guard/unadmitted", "generic", facts, decision)
expect(report).to_contain("profile.status=not-admitted\n")
expect(report).to_contain("profile.size_p95=unknown\n")
expect(report).to_contain("profile.lookups_p95=unknown\n")
```

</details>

#### CP-GUARD-05 an explicit hash request cannot bypass semantic proofs

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.policy = "moderate"
facts.attribute = "hash"
facts.mutation_epoch_stable = false
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val report = collection_plan_explain("guard/mutation", "generic", facts, decision)
expect(report).to_contain("reason=semantic-proof-missing\n")
expect(report).to_contain("rejected.hash=semantic-proof-missing\n")
```

</details>

#### CP-GUARD-06 exposes measured collision rejection without execution claims

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-010 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.policy = "moderate"
facts.hard_size_bound = -1
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 40
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
val report = collection_plan_explain("guard/collisions", "generic", facts, decision)
expect(report).to_contain("selected=ordered\n")
expect(report).to_contain("rejected.hash=profile-hash-collisions\n")
expect(report).to_contain("\nextra_memory_bytes=48\n")
expect(report).to_contain("\nmemory_budget=64\n")
```

</details>

#### CP-GUARD-07 rejects an over-budget hash candidate and explains its fitting alternative

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.policy = "moderate"
facts.static_size = 100
facts.hard_size_bound = -1
facts.memory_budget_bytes = 48
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
val report = collection_plan_explain("guard/memory-alternative", "generic", facts, decision)
expect(report).to_contain("rejected.hash=memory-budget-exceeded\n")
expect(report).to_contain("\nextra_memory_bytes=48\n")
expect(report).to_contain("\nmemory_budget=48\n")
```

</details>

#### CP-GUARD-08 an explicit attribute cannot admit an unknown memory estimate

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.policy = "moderate"
facts.attribute = "hash"
facts.hash_extra_memory_bytes = -1
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val report = collection_plan_explain("guard/memory-unknown", "generic", facts, decision)
expect(report).to_contain("rejected.hash=memory-estimate-unproven\n")
expect(report).to_contain("candidate.hash.extra_memory_bytes=unknown\n")
expect(report).to_contain("fallback=original-on-rejection\n")
```

</details>

#### CP-GUARD-09 admitted profile pressure cannot replace an absent memory budget

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-010 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.hard_size_bound = -1
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.memory_budget_bytes = -1
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
val report = collection_plan_explain("guard/memory-profile", "generic", facts, decision)
expect(report).to_contain("reason=memory-budget-unproven\n")
expect(report).to_contain("\nmemory_budget=unknown\n")
```

</details>

#### CP-GUARD-10 admits a proved zero-extra-memory candidate under a zero budget

- prepare typed collection fixtures
- inspect the selected collection plan
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-009 REQ-011
step("prepare typed collection fixtures")
var facts = collection_guard_fixture()
facts.memory_budget_bytes = 0
step("inspect the selected collection plan")
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
val report = collection_plan_explain("guard/memory-zero", "generic", facts, decision)
expect(report).to_contain("\nextra_memory_bytes=0\n")
expect(report).to_contain("\nmemory_budget=0\n")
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

- `REQ-009`
- `REQ-010`
- `REQ-011`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2166cbacd2bbfec93dfe396f13b45e590430677a84d35faa9e099bcdcfba3f25`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2166cbacd2bbfec93dfe396f13b45e590430677a84d35faa9e099bcdcfba3f25`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2166cbacd2bbfec93dfe396f13b45e590430677a84d35faa9e099bcdcfba3f25`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 03_system/app/compiler/feature/collection_planner_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/collection_planner_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/compiler/feature/collection_planner_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-GUARD-01 rejects a static size contradicting its hard bound' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_spec.spl:105:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-GUARD-02 rejects an admitted profile exceeding its hard bound' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_spec.spl:122:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-GUARD-03 accepts a small quiet workload exactly at its bound' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/compiler/feature/collection_planner_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
