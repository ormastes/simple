# algorithm_redesign_advisor_descriptors_spec

> Executable specification of the descriptor-level advisors in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# algorithm_redesign_advisor_descriptors_spec

Executable specification of the descriptor-level advisors in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/algorithm_redesign_advisor_descriptors_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the descriptor-level advisors in
`src/compiler/35.semantics/perf/algorithm_redesign_advisor_v1.spl`. Three
superlinear patterns survive even in functional collection syntax and need a
redesign, not a rewrite: a fold that copies its growing accumulator
(1 + 2 + ... + n work), a lazy view enumerated more than once, and a nested
key-matching scan. Each advisor turns a plain descriptor of the pattern into a
cost bound, a finding, and a `ReviewRequired` algorithm-change candidate, and
never offers a `VerifiedSafe` bulk fix. Audience: owners of
`src/compiler/35.semantics/perf/` and of the lint that renders these findings.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/algorithm_redesign_advisor_descriptors_spec.spl`.
Scenarios fill a descriptor, call one advisor and read bounds, rule codes,
applicability and the strategy. Typed-HIR detection of the same patterns is
specified in `algorithm_redesign_advisor_hir_spec.spl`.

## Compatibility and limitations
Cost expressions are compared through a small renderer in this spec, so a bound
is specified by its shape (sum, product, log, size of a named parameter) and not
by object identity. The join advisor never claims linear total work: the number
of output matches k stays in every bound that produces pairs.

## Verification guidance and troubleshooting
A wrong strategy usually means the policy or the key laws were misread: the
strategy depends on the memory scope first, then on the complexity policy and
hash consistency, and only then on the result shape. A missing finding means
the pattern guard returned no advice.

## Scenarios

### growing accumulator advisor

#### offers nothing when the step does not copy the accumulator

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a descriptor whose step appends in place
   - Expected: analyze_growing_accumulator_v1(desc).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Analyze a descriptor whose step appends in place")
var desc = ad_acc()
desc.copies_entire_accumulator_each_step = false
expect(analyze_growing_accumulator_v1(desc).?).to_equal(false)  # oracle: an in-place append is linear, so there is no redesign to advise
```

</details>

#### charges triangular work and allocation and asks for review, never a safe fix

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze an ordered fold that copies its accumulator
   - Expected: ad_ce(advice.work_bound.expression) equals `"tri(len(items))")  # oracle: copying 1 + 2 + ... + n elements is a triangula... (full value in folded executable source)`
   - Expected: ad_ce(advice.alloc_bytes_bound.expression) equals `"tri(len(items))")  # oracle: every copy also allocates, so bytes follow the ... (full value in folded executable source)`
   - Expected: advice.work_bound.resource equals `PerfResourceDimension.Work)  # oracle: the first bound is the work dimension`
   - Expected: advice.alloc_bytes_bound.resource equals `PerfResourceDimension.AllocBytesTotal)  # oracle: the second bound is total a... (full value in folded executable source)`
   - Expected: advice.work_bound.regime equals `BoundRegime.WorstCase)  # oracle: the copy cost is paid on every run, so it i... (full value in folded executable source)`
   - Expected: advice.work_bound.rendered_expression equals `"1 + 2 + ... + n = O(n^2) where n = length(items)")  # oracle: the rendering ... (full value in folded executable source)`
   - Expected: advice.work_bound.provenance_id equals `"prov:growing_acc:concat_all")  # oracle: provenance is keyed by function id`
   - Expected: advice.finding.rule_code equals `"PERF-ALLOC-001")  # oracle: the allocation rule owns this finding`
   - Expected: advice.finding.stable_occurrence_id equals `"PERF-ALLOC-001:growing_acc:concat_all:10")  # oracle: occurrence id is rule,... (full value in folded executable source)`
   - Expected: advice.finding.tier equals `PerfAnalysisTier.T1FastLocal)  # oracle: the pattern is found by a local synt... (full value in folded executable source)`
   - Expected: advice.candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: an algorithm change is never ... (full value in folded executable source)`
   - Expected: advice.candidate.fix_kind equals `PerfFixKind.AlgorithmChange)  # oracle: the fix changes the algorithm, not th... (full value in folded executable source)`
   - Expected: advice.candidate.family equals `LoopIdiomFamily.OrderedFold)  # oracle: the candidate is an ordered fold rewrite`
   - Expected: advice.candidate.replacement_preview equals `"var acc = []\nfor item in items:\n    acc.append(item)")  # oracle: the prev... (full value in folded executable source)`
   - Expected: advice.candidate.obligations.len() equals `13)  # oracle: one status per safety obligation kind`
   - Expected: ad_obligation(advice.candidate, SafetyObligationKind.CollectionIdentity) equals `"open: verify no callback retains intermediate accumulator snapshots")  # ora... (full value in folded executable source)`
   - Expected: ad_obligation(advice.candidate, SafetyObligationKind.Aliasing) equals `"open: algorithmic redesign requires explicit human/policy review")  # oracle... (full value in folded executable source)`
   - Expected: ad_obligation(advice.candidate, SafetyObligationKind.RevisionCurrency) equals `"ok: current snapshot")  # oracle: with both revision strings present the rev... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Analyze an ordered fold that copies its accumulator")
val advice = analyze_growing_accumulator_v1(ad_acc()).unwrap()
expect(ad_ce(advice.work_bound.expression)).to_equal("tri(len(items))")  # oracle: copying 1 + 2 + ... + n elements is a triangular sum over the input length
expect(ad_ce(advice.alloc_bytes_bound.expression)).to_equal("tri(len(items))")  # oracle: every copy also allocates, so bytes follow the same sum
expect(advice.work_bound.resource).to_equal(PerfResourceDimension.Work)  # oracle: the first bound is the work dimension
expect(advice.alloc_bytes_bound.resource).to_equal(PerfResourceDimension.AllocBytesTotal)  # oracle: the second bound is total allocated bytes
expect(advice.work_bound.regime).to_equal(BoundRegime.WorstCase)  # oracle: the copy cost is paid on every run, so it is a worst-case bound
expect(advice.work_bound.rendered_expression).to_equal("1 + 2 + ... + n = O(n^2) where n = length(items)")  # oracle: the rendering names n as the input length
expect(advice.work_bound.provenance_id).to_equal("prov:growing_acc:concat_all")  # oracle: provenance is keyed by function id
expect(advice.finding.rule_code).to_equal("PERF-ALLOC-001")  # oracle: the allocation rule owns this finding
expect(advice.finding.stable_occurrence_id).to_equal("PERF-ALLOC-001:growing_acc:concat_all:10")  # oracle: occurrence id is rule, kind, function and span line
expect(advice.finding.message).to_start_with("Ordered fold copies growing accumulator 'acc' on each step")  # oracle: a functional fold is labelled as an ordered fold
expect(advice.finding.tier).to_equal(PerfAnalysisTier.T1FastLocal)  # oracle: the pattern is found by a local syntactic scan
expect(advice.candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: an algorithm change is never mechanically safe
expect(advice.candidate.fix_kind).to_equal(PerfFixKind.AlgorithmChange)  # oracle: the fix changes the algorithm, not the syntax
expect(advice.candidate.family).to_equal(LoopIdiomFamily.OrderedFold)  # oracle: the candidate is an ordered fold rewrite
expect(advice.candidate.replacement_preview).to_equal("var acc = []\nfor item in items:\n    acc.append(item)")  # oracle: the preview mutates one local builder in place
expect(advice.candidate.obligations.len()).to_equal(13)  # oracle: one status per safety obligation kind
expect(ad_obligation(advice.candidate, SafetyObligationKind.CollectionIdentity)).to_equal("open: verify no callback retains intermediate accumulator snapshots")  # oracle: the primary gap is whether anyone retains a snapshot
expect(ad_obligation(advice.candidate, SafetyObligationKind.Aliasing)).to_equal("open: algorithmic redesign requires explicit human/policy review")  # oracle: every other obligation is left to review
expect(ad_obligation(advice.candidate, SafetyObligationKind.RevisionCurrency)).to_equal("ok: current snapshot")  # oracle: with both revision strings present the revision obligation is met
```

</details>

<details>
<summary>Advanced: labels a plain loop and records missing revision metadata</summary>

#### labels a plain loop and records missing revision metadata

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a loop whose revision, then its dependency fingerprint, is blank
   - Expected: ad_obligation(analyze_growing_accumulator_v1(no_rev).unwrap().candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank revision cannot be chec... (full value in folded executable source)`
   - Expected: ad_obligation(analyze_growing_accumulator_v1(no_dep).unwrap().candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank dependency fingerprint ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Analyze a loop whose revision, then its dependency fingerprint, is blank")
var loop_desc = ad_acc()
loop_desc.is_functional_fold = false
expect(analyze_growing_accumulator_v1(loop_desc).unwrap().finding.message).to_start_with("Loop copies growing accumulator")  # oracle: a non-fold is labelled a loop
var no_rev = loop_desc
no_rev.semantic_revision = ""
expect(ad_obligation(analyze_growing_accumulator_v1(no_rev).unwrap().candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank revision cannot be checked for currency
var no_dep = loop_desc
no_dep.dependency_fingerprint = ""
expect(ad_obligation(analyze_growing_accumulator_v1(no_dep).unwrap().candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank dependency fingerprint is equally unverifiable
```

</details>


</details>

### repeated lazy view advisor

<details>
<summary>Advanced: needs two enumerations or one enumeration inside a loop</summary>

#### needs two enumerations or one enumeration inside a loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze zero and one enumerations with no loop
   - Expected: analyze_repeated_lazy_view_v1(ad_view(0, None)).? is false
   - Expected: analyze_repeated_lazy_view_v1(ad_view(1, None)).? is false
- Analyze two enumerations, and one enumeration inside a loop
   - Expected: analyze_repeated_lazy_view_v1(ad_view(2, None)).? is true
   - Expected: analyze_repeated_lazy_view_v1(ad_view(1, Some("queries"))).? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Analyze zero and one enumerations with no loop")
expect(analyze_repeated_lazy_view_v1(ad_view(0, None)).?).to_equal(false)  # oracle: a view that is never enumerated costs nothing
expect(analyze_repeated_lazy_view_v1(ad_view(1, None)).?).to_equal(false)  # oracle: one enumeration computes the pipeline once
step("Analyze two enumerations, and one enumeration inside a loop")
expect(analyze_repeated_lazy_view_v1(ad_view(2, None)).?).to_equal(true)  # oracle: the pipeline runs twice
expect(analyze_repeated_lazy_view_v1(ad_view(1, Some("queries"))).?).to_equal(true)  # oracle: one enumeration per loop iteration runs the pipeline once per iteration
```

</details>


</details>

<details>
<summary>Advanced: charges the pipeline once per enumeration and per loop iteration</summary>

#### charges the pipeline once per enumeration and per loop iteration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Charge three plain enumerations, three inside a loop, and one inside a loop
   - Expected: ad_ce(three.recomputed_work_bound.expression) equals `"(3 * len(records))")  # oracle: a fixed number of passes over the source`
   - Expected: three.recomputed_work_bound.rendered_expression equals `"3 * length(records)")  # oracle: the rendering shows passes times source length`
   - Expected: ad_ce(looped.recomputed_work_bound.expression) equals `"((3 * len(queries)) * len(records))")  # oracle: passes per iteration times ... (full value in folded executable source)`
   - Expected: looped.recomputed_work_bound.rendered_expression equals `"3 * length(queries) * length(records)")  # oracle: the rendering lists both ... (full value in folded executable source)`
   - Expected: ad_ce(once.recomputed_work_bound.expression) equals `"(len(queries) * len(records))")  # oracle: a single pass per iteration needs... (full value in folded executable source)`
   - Expected: once.recomputed_work_bound.regime equals `BoundRegime.WorstCase)  # oracle: recomputation happens on every run`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Charge three plain enumerations, three inside a loop, and one inside a loop")
val three = analyze_repeated_lazy_view_v1(ad_view(3, None)).unwrap()
expect(ad_ce(three.recomputed_work_bound.expression)).to_equal("(3 * len(records))")  # oracle: a fixed number of passes over the source
expect(three.recomputed_work_bound.rendered_expression).to_equal("3 * length(records)")  # oracle: the rendering shows passes times source length
val looped = analyze_repeated_lazy_view_v1(ad_view(3, Some("queries"))).unwrap()
expect(ad_ce(looped.recomputed_work_bound.expression)).to_equal("((3 * len(queries)) * len(records))")  # oracle: passes per iteration times iterations times source length
expect(looped.recomputed_work_bound.rendered_expression).to_equal("3 * length(queries) * length(records)")  # oracle: the rendering lists both lengths
val once = analyze_repeated_lazy_view_v1(ad_view(1, Some("queries"))).unwrap()
expect(ad_ce(once.recomputed_work_bound.expression)).to_equal("(len(queries) * len(records))")  # oracle: a single pass per iteration needs no constant factor
expect(once.recomputed_work_bound.regime).to_equal(BoundRegime.WorstCase)  # oracle: recomputation happens on every run
```

</details>


</details>

<details>
<summary>Advanced: emits the cost finding for expensive or looped pipelines and the allocation finding for allocating or repeated ones</summary>

#### emits the cost finding for expensive or looped pipelines and the allocation finding for allocating or repeated ones

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Enumerate a cheap non-allocating view twice
   - Expected: rules_of(ad_view(2, None)) equals `"PERF-ALLOC-001")  # oracle: two passes allocate again, but nothing marks the... (full value in folded executable source)`
- Mark the pipeline expensive
   - Expected: rules_of(expensive) equals `"PERF-COST-001,PERF-ALLOC-001")  # oracle: an expensive repeated pipeline get... (full value in folded executable source)`
- Enumerate once inside a loop, without and with an allocating stage
   - Expected: rules_of(ad_view(1, Some("queries"))) equals `"PERF-COST-001")  # oracle: a single enumeration per iteration neither repeat... (full value in folded executable source)`
   - Expected: rules_of(allocating) equals `"PERF-COST-001,PERF-ALLOC-001")  # oracle: an allocating stage adds the alloc... (full value in folded executable source)`
   - Expected: first.stable_occurrence_id equals `"PERF-COST-001:lazy_view:reuse_view:pipeline")  # oracle: occurrence id is ru... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Enumerate a cheap non-allocating view twice")
val rules_of = fn(desc: RepeatedLazyViewDescriptorV1) -> text:
    var codes: [text] = []
    for f in analyze_repeated_lazy_view_v1(desc).unwrap().findings:
        codes.push(f.rule_code)
    codes.join(",")
expect(rules_of(ad_view(2, None))).to_equal("PERF-ALLOC-001")  # oracle: two passes allocate again, but nothing marks the pipeline expensive
step("Mark the pipeline expensive")
var expensive = ad_view(2, None)
expensive.has_expensive_transform_or_filter = true
expect(rules_of(expensive)).to_equal("PERF-COST-001,PERF-ALLOC-001")  # oracle: an expensive repeated pipeline gets both findings, cost first
step("Enumerate once inside a loop, without and with an allocating stage")
expect(rules_of(ad_view(1, Some("queries")))).to_equal("PERF-COST-001")  # oracle: a single enumeration per iteration neither repeats nor allocates by itself
var allocating = ad_view(1, Some("queries"))
allocating.stage_allocates_each_pass = true
expect(rules_of(allocating)).to_equal("PERF-COST-001,PERF-ALLOC-001")  # oracle: an allocating stage adds the allocation finding
val first = analyze_repeated_lazy_view_v1(expensive).unwrap().findings[0]
expect(first.stable_occurrence_id).to_equal("PERF-COST-001:lazy_view:reuse_view:pipeline")  # oracle: occurrence id is rule, kind, function and view binding
expect(first.message).to_contain("recomputes upstream stages (2 * length(records))")  # oracle: the message carries the rendered bound
```

</details>


</details>

#### blocks materialization when the stages have effects or the scope forbids allocation

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a clean pipeline
   - Expected: clean.candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: materializing once is a revie... (full value in folded executable source)`
   - Expected: clean.candidate.rule_id equals `"PERF-ALLOC-001")  # oracle: an offered fix keeps the allocation rule`
   - Expected: clean.candidate.disabled_reason.? is false
   - Expected: clean.candidate.replacement_preview equals `"val pipeline_materialized = pipeline.collect()")  # oracle: the preview coll... (full value in folded executable source)`
   - Expected: ad_obligation(clean.candidate, SafetyObligationKind.ResourceRestrictions) equals `"open: materializing lazy view once adds O(n) peak live buffer")  # oracle: t... (full value in folded executable source)`
- Add observable stage effects, then a nogc scope, then both
   - Expected: effect_res.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: running effects once instead of ... (full value in folded executable source)`
   - Expected: effect_res.candidate.rule_id equals `"PERF-FIX-001")  # oracle: a blocked fix is reported under the fix-refusal rule`
   - Expected: nogc_res.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: a materialized buffer needs the ... (full value in folded executable source)`
- Blank the revision and the dependency fingerprint
   - Expected: ad_obligation(analyze_repeated_lazy_view_v1(no_rev).unwrap().candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank revision is unverifiable`
   - Expected: ad_obligation(analyze_repeated_lazy_view_v1(no_dep).unwrap().candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank fingerprint is unverifi... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Analyze a clean pipeline")
val clean = analyze_repeated_lazy_view_v1(ad_view(2, None)).unwrap()
expect(clean.candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: materializing once is a review decision
expect(clean.candidate.rule_id).to_equal("PERF-ALLOC-001")  # oracle: an offered fix keeps the allocation rule
expect(clean.candidate.disabled_reason.?).to_equal(false)  # oracle: nothing blocks it
expect(clean.candidate.replacement_preview).to_equal("val pipeline_materialized = pipeline.collect()")  # oracle: the preview collects the view once
expect(clean.candidate.resource_tradeoff_note).to_contain("Materializing once trades O(length(records)) auxiliary storage")  # oracle: the memory cost of the fix is stated
expect(ad_obligation(clean.candidate, SafetyObligationKind.ResourceRestrictions)).to_equal("open: materializing lazy view once adds O(n) peak live buffer")  # oracle: the primary gap is the extra live buffer
step("Add observable stage effects, then a nogc scope, then both")
var effects = ad_view(2, None)
effects.stage_has_observable_effects = true
val effect_res = analyze_repeated_lazy_view_v1(effects).unwrap()
expect(effect_res.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: running effects once instead of per pass changes behaviour
expect(effect_res.candidate.rule_id).to_equal("PERF-FIX-001")  # oracle: a blocked fix is reported under the fix-refusal rule
expect(effect_res.candidate.disabled_reason.unwrap()).to_contain("observable side effects")  # oracle: the reason names the effects
var nogc = ad_view(2, None)
nogc.in_nogc_scope = true
val nogc_res = analyze_repeated_lazy_view_v1(nogc).unwrap()
expect(nogc_res.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: a materialized buffer needs the heap
expect(nogc_res.candidate.disabled_reason.unwrap()).to_contain("nogc scope")  # oracle: the reason names the scope
var both = effects
both.in_nogc_scope = true
expect(analyze_repeated_lazy_view_v1(both).unwrap().candidate.disabled_reason.unwrap()).to_contain("observable side effects")  # oracle: effects are reported before the scope
step("Blank the revision and the dependency fingerprint")
var no_rev = ad_view(2, None)
no_rev.semantic_revision = ""
expect(ad_obligation(analyze_repeated_lazy_view_v1(no_rev).unwrap().candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank revision is unverifiable
var no_dep = ad_view(2, None)
no_dep.dependency_fingerprint = ""
expect(ad_obligation(analyze_repeated_lazy_view_v1(no_dep).unwrap().candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank fingerprint is unverifiable
```

</details>

### nested key join advisor: strategy choice

#### needs both an outer and an inner collection name

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Blank the outer name, the inner name, and use whitespace only
   - Expected: analyze_nested_key_join_v1(no_outer).? is false
   - Expected: analyze_nested_key_join_v1(no_inner).? is false
   - Expected: analyze_nested_key_join_v1(blank_outer).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Blank the outer name, the inner name, and use whitespace only")
var no_outer = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
no_outer.outer_param = ""
expect(analyze_nested_key_join_v1(no_outer).?).to_equal(false)  # oracle: without an outer collection there is no scan to redesign
var no_inner = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
no_inner.inner_param = "  "
expect(analyze_nested_key_join_v1(no_inner).?).to_equal(false)  # oracle: whitespace is not a collection name
var blank_outer = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
blank_outer.outer_param = "   "
expect(analyze_nested_key_join_v1(blank_outer).?).to_equal(false)  # oracle: the outer name is trimmed before the check
```

</details>

#### picks the index strategy from memory scope, policy, hash laws, orderability and result shape

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run every combination of the inputs the strategy depends on
   - Expected: ad_strategy_name(advice.recommended_strategy) equals `row.5)  # oracle: fixed memory wins, then worst-case policy or inconsistent h... (full value in folded executable source)`
   - Expected: advice.tradeoff.includes_output_match_term_k equals `row.6)  # oracle: only a per-outer count avoids producing the matches themselves`
   - Expected: advice.tradeoff.proposed_work_bound.regime equals `row.7)  # oracle: hash bounds are expected-case, every other bound is worst-case`
   - Expected: advice.tradeoff.hash_worst_case_collision_caution equals `cautious)  # oracle: a collision caution is due whenever hashing is not trust... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Run every combination of the inputs the strategy depends on")
val rows: [(JoinResultShapeKind, text, bool, bool, bool, text, bool, BoundRegime, text)] = [
    (JoinResultShapeKind.GroupedPerOuter, "moderate", false, true, true, "hash_group_by", true, BoundRegime.Expected, "O(n + m + k) expected"),
    (JoinResultShapeKind.CountsPerOuter, "moderate", false, true, true, "hash_count_by", false, BoundRegime.Expected, "O(n + m) expected"),
    (JoinResultShapeKind.FlatPairs, "moderate", false, true, true, "hash_equi_join", true, BoundRegime.Expected, "O(n + m + k) expected"),
    (JoinResultShapeKind.GroupedPerOuter, "robust", false, true, true, "sorted_index", true, BoundRegime.WorstCase, "O((n + m) * log(m) + k) worst-case"),
    (JoinResultShapeKind.FlatPairs, "critical", false, true, true, "sorted_index", true, BoundRegime.WorstCase, "O((n + m) * log(m) + k) worst-case"),
    (JoinResultShapeKind.CountsPerOuter, "robust", false, true, true, "sorted_index", false, BoundRegime.WorstCase, "O((n + m) * log(m)) worst-case"),
    (JoinResultShapeKind.GroupedPerOuter, "critical", false, true, false, "retain_scan", true, BoundRegime.WorstCase, "O(n * m + k) worst-case"),
    (JoinResultShapeKind.CountsPerOuter, "robust", false, true, false, "retain_scan", false, BoundRegime.WorstCase, "O(n * m + k) worst-case"),
    (JoinResultShapeKind.GroupedPerOuter, "moderate", true, true, true, "retain_scan", true, BoundRegime.WorstCase, "O(n * m + k) worst-case"),
    (JoinResultShapeKind.CountsPerOuter, "robust", true, true, true, "retain_scan", false, BoundRegime.WorstCase, "O(n * m + k) worst-case"),
    (JoinResultShapeKind.GroupedPerOuter, "moderate", false, false, true, "sorted_index", true, BoundRegime.WorstCase, "O((n + m) * log(m) + k) worst-case"),
    (JoinResultShapeKind.GroupedPerOuter, "moderate", false, false, false, "retain_scan", true, BoundRegime.WorstCase, "O(n * m + k) worst-case")
]
for row in rows:
    var desc = ad_join(row.0, row.1)
    desc.in_nogc_or_fixed_memory_scope = row.2
    desc.key_equality_consistent_with_hash = row.3
    desc.key_orderable = row.4
    val advice = ad_join_advice(desc)
    expect(ad_strategy_name(advice.recommended_strategy)).to_equal(row.5)  # oracle: fixed memory wins, then worst-case policy or inconsistent hashing picks sorted or scan by orderability, otherwise the result shape picks the hash form
    expect(advice.tradeoff.includes_output_match_term_k).to_equal(row.6)  # oracle: only a per-outer count avoids producing the matches themselves
    expect(advice.tradeoff.proposed_work_bound.regime).to_equal(row.7)  # oracle: hash bounds are expected-case, every other bound is worst-case
    expect(advice.tradeoff.proposed_work_bound.rendered_expression).to_start_with(row.8)  # oracle: the rendered bound names the strategy's complexity
    val cautious = row.2 or (not row.3) or row.1 == "robust" or row.1 == "critical"
    expect(advice.tradeoff.hash_worst_case_collision_caution).to_equal(cautious)  # oracle: a collision caution is due whenever hashing is not trusted for the worst case
```

</details>

#### writes each strategy's replacement preview

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Preview the grouped, counted and flat hash strategies
   - Expected: grouped equals `"val by_key = orders.iter().group_by(inner -> order.user_id)\nusers.iter().ma... (full value in folded executable source)`
   - Expected: counted equals `"val counts = orders.iter().count_by(inner -> order.user_id)\nusers.iter().ma... (full value in folded executable source)`
   - Expected: flat equals `"val by_key = orders.iter().group_by(inner -> order.user_id)\nusers.iter().fl... (full value in folded executable source)`
- Preview the sorted strategy for a grouped and for a flat result, and the retained scan
   - Expected: sorted_grouped equals `"val sorted_by_key = orders.iter().stable_sort_by_key(inner -> order.user_id)... (full value in folded executable source)`
   - Expected: sorted_flat equals `"val sorted_by_key = orders.iter().stable_sort_by_key(inner -> order.user_id)... (full value in folded executable source)`
   - Expected: ad_join_advice(retained).candidate.replacement_preview equals `"for user in users:\n    for order in orders")  # oracle: a retained scan lea... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Preview the grouped, counted and flat hash strategies")
val grouped = ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")).candidate.replacement_preview
expect(grouped).to_equal("val by_key = orders.iter().group_by(inner -> order.user_id)\nusers.iter().map(outer -> by_key.get_or_empty(user.id)).collect()")  # oracle: group the inner collection once, then look each outer key up
val counted = ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "moderate")).candidate.replacement_preview
expect(counted).to_equal("val counts = orders.iter().count_by(inner -> order.user_id)\nusers.iter().map(outer -> counts.get_or_zero(user.id)).collect()")  # oracle: a per-outer count only needs a count index
val flat = ad_join_advice(ad_join(JoinResultShapeKind.FlatPairs, "moderate")).candidate.replacement_preview
expect(flat).to_equal("val by_key = orders.iter().group_by(inner -> order.user_id)\nusers.iter().flat_map(outer -> by_key.get_or_empty(user.id).iter().map(inner -> (outer, inner))).collect()")  # oracle: a flat result pairs each outer item with its bucket
step("Preview the sorted strategy for a grouped and for a flat result, and the retained scan")
val sorted_grouped = ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "robust")).candidate.replacement_preview
expect(sorted_grouped).to_equal("val sorted_by_key = orders.iter().stable_sort_by_key(inner -> order.user_id)\nusers.iter().map(outer -> sorted_by_key.equal_range(user.id)).collect()")  # oracle: a grouped result looks each outer key up as an equal range
val sorted_flat = ad_join_advice(ad_join(JoinResultShapeKind.FlatPairs, "robust")).candidate.replacement_preview
expect(sorted_flat).to_equal("val sorted_by_key = orders.iter().stable_sort_by_key(inner -> order.user_id)")  # oracle: a flat result only gets the sorted index, the pairing stays with the caller
var retained = ad_join(JoinResultShapeKind.GroupedPerOuter, "robust")
retained.key_orderable = false
expect(ad_join_advice(retained).candidate.replacement_preview).to_equal("for user in users:\n    for order in orders")  # oracle: a retained scan leaves the original text untouched
```

</details>

#### states the bound expressions of each strategy including the output match term

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the original, proposed and auxiliary bounds of a grouped hash join
   - Expected: ad_ce(grouped.tradeoff.original_work_bound.expression) equals `"(len(users) * len(orders))")  # oracle: the nested scan visits every pair`
   - Expected: ad_ce(grouped.tradeoff.proposed_work_bound.expression) equals `"(len(users) + len(orders) + matches(matches))")  # oracle: build, probe and ... (full value in folded executable source)`
   - Expected: ad_ce(grouped.tradeoff.extra_aux_memory_bound.expression) equals `"(distinct(orders) + len(orders))")  # oracle: the index holds the distinct k... (full value in folded executable source)`
   - Expected: grouped.tradeoff.extra_aux_memory_bound.resource equals `PerfResourceDimension.AuxPeakBytes)  # oracle: the index is auxiliary peak me... (full value in folded executable source)`
- Read the proposed bounds of the counted, sorted and retained strategies
   - Expected: ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "moderate")).tradeoff.proposed_work_bound.expression) equals `"(len(users) + len(orders))")  # oracle: counting needs no match term`
   - Expected: ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "robust")).tradeoff.proposed_work_bound.expression) equals `"(((len(users) + len(orders)) * log(len(orders))) + matches(matches))")  # or... (full value in folded executable source)`
   - Expected: ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "robust")).tradeoff.proposed_work_bound.expression) equals `"((len(users) + len(orders)) * log(len(orders)))")  # oracle: without matches... (full value in folded executable source)`
   - Expected: ad_ce(ad_join_advice(scan).tradeoff.proposed_work_bound.expression) equals `"((len(users) * len(orders)) + matches(matches))")  # oracle: the retained sc... (full value in folded executable source)`
   - Expected: ad_ce(ad_join_advice(counted_scan).tradeoff.proposed_work_bound.expression) equals `"(len(users) * len(orders))")  # oracle: a retained counting scan has no k term`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Read the original, proposed and auxiliary bounds of a grouped hash join")
val grouped = ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate"))
expect(ad_ce(grouped.tradeoff.original_work_bound.expression)).to_equal("(len(users) * len(orders))")  # oracle: the nested scan visits every pair
expect(ad_ce(grouped.tradeoff.proposed_work_bound.expression)).to_equal("(len(users) + len(orders) + matches(matches))")  # oracle: build, probe and emit the k matches
expect(ad_ce(grouped.tradeoff.extra_aux_memory_bound.expression)).to_equal("(distinct(orders) + len(orders))")  # oracle: the index holds the distinct keys and the m entries
expect(grouped.tradeoff.extra_aux_memory_bound.resource).to_equal(PerfResourceDimension.AuxPeakBytes)  # oracle: the index is auxiliary peak memory
step("Read the proposed bounds of the counted, sorted and retained strategies")
expect(ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "moderate")).tradeoff.proposed_work_bound.expression)).to_equal("(len(users) + len(orders))")  # oracle: counting needs no match term
expect(ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "robust")).tradeoff.proposed_work_bound.expression)).to_equal("(((len(users) + len(orders)) * log(len(orders))) + matches(matches))")  # oracle: sort the inner collection, probe by binary search, plus the matches
expect(ad_ce(ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "robust")).tradeoff.proposed_work_bound.expression)).to_equal("((len(users) + len(orders)) * log(len(orders)))")  # oracle: without matches the sorted bound has no k term
var scan = ad_join(JoinResultShapeKind.GroupedPerOuter, "critical")
scan.key_orderable = false
expect(ad_ce(ad_join_advice(scan).tradeoff.proposed_work_bound.expression)).to_equal("((len(users) * len(orders)) + matches(matches))")  # oracle: the retained scan keeps n * m and still adds k
var counted_scan = ad_join(JoinResultShapeKind.CountsPerOuter, "critical")
counted_scan.key_orderable = false
expect(ad_ce(ad_join_advice(counted_scan).tradeoff.proposed_work_bound.expression)).to_equal("(len(users) * len(orders))")  # oracle: a retained counting scan has no k term
```

</details>

### nested key join advisor: findings and obligations

#### keeps shape, duplicates and order claims and the duplicate-key quadratic warning

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Advise a grouped join with possible duplicate keys
   - Expected: grouped.tradeoff.preserves_grouped_shape is true
   - Expected: grouped.tradeoff.flat_join_rejected_for_shape is true
   - Expected: grouped.tradeoff.preserves_duplicate_keys is true
   - Expected: grouped.tradeoff.preserves_stable_order is true
   - Expected: grouped.tradeoff.can_duplicate_keys_cause_quadratic_output is true
   - Expected: grouped.tradeoff.hash_equality_assumptions.len() equals `3)  # oracle: equality law, immutability and bucket order are the three assum... (full value in folded executable source)`
   - Expected: grouped.tradeoff.hash_equality_assumptions[0] equals `"Key equality (order.user_id == user.id) must be pure and consistent with has... (full value in folded executable source)`
- Advise it again with unique keys, and with a flat and a counted result
   - Expected: ad_join_advice(unique).tradeoff.can_duplicate_keys_cause_quadratic_output is false
   - Expected: flat.tradeoff.preserves_grouped_shape is false
   - Expected: flat.tradeoff.flat_join_rejected_for_shape is false
   - Expected: counted.tradeoff.can_duplicate_keys_cause_quadratic_output is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Advise a grouped join with possible duplicate keys")
val grouped = ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate"))
expect(grouped.tradeoff.preserves_grouped_shape).to_equal(true)  # oracle: a grouped result keeps its per-outer sublists
expect(grouped.tradeoff.flat_join_rejected_for_shape).to_equal(true)  # oracle: a flat join would drop unmatched outers and merge sublists (S16)
expect(grouped.tradeoff.preserves_duplicate_keys).to_equal(true)  # oracle: S17 buckets keep duplicate keys
expect(grouped.tradeoff.preserves_stable_order).to_equal(true)  # oracle: S17 buckets keep insertion order
expect(grouped.tradeoff.can_duplicate_keys_cause_quadratic_output).to_equal(true)  # oracle: duplicate keys can make the match count reach n * m
expect(grouped.tradeoff.hash_equality_assumptions.len()).to_equal(3)  # oracle: equality law, immutability and bucket order are the three assumptions
expect(grouped.tradeoff.hash_equality_assumptions[0]).to_equal("Key equality (order.user_id == user.id) must be pure and consistent with hash (a == b => hash(a) == hash(b))")  # oracle: the first law names the two key expressions
step("Advise it again with unique keys, and with a flat and a counted result")
var unique = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
unique.duplicate_keys_possible = false
expect(ad_join_advice(unique).tradeoff.can_duplicate_keys_cause_quadratic_output).to_equal(false)  # oracle: unique keys bound the matches by the outer length
val flat = ad_join_advice(ad_join(JoinResultShapeKind.FlatPairs, "moderate"))
expect(flat.tradeoff.preserves_grouped_shape).to_equal(false)  # oracle: a flat result has no sublists to preserve
expect(flat.tradeoff.flat_join_rejected_for_shape).to_equal(false)  # oracle: a flat result may use the flat join
val counted = ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "moderate"))
expect(counted.tradeoff.can_duplicate_keys_cause_quadratic_output).to_equal(false)  # oracle: a count never materializes the matches
```

</details>

#### composes the review note from the shape, match term, memory cost and collision policy

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the note of a grouped, hashed, moderate-policy join
   - Expected: grouped does not contain `collision caution`
- Read the note of a counted join under a critical policy
   - Expected: counted does not contain `Preserves grouped per-outer shape`
   - Expected: counted does not contain `output match count k`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Read the note of a grouped, hashed, moderate-policy join")
val grouped = ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")).candidate.resource_tradeoff_note
expect(grouped).to_contain("Preserves grouped per-outer shape")  # oracle: S16 a grouped result states that it keeps its shape
expect(grouped).to_contain("Multi-value buckets preserve duplicate keys and deterministic stable order (S17).")  # oracle: S17 is always stated
expect(grouped).to_contain("output match count k is retained")  # oracle: a bound with k explains why k stays
expect(grouped).to_contain("Requires extra auxiliary memory O(distinct_keys(orders) + m)")  # oracle: the memory cost is always stated
expect(grouped.contains("collision caution")).to_equal(false)  # oracle: a trusted hash under a moderate policy needs no caution
step("Read the note of a counted join under a critical policy")
val counted = ad_join_advice(ad_join(JoinResultShapeKind.CountsPerOuter, "critical")).candidate.resource_tradeoff_note
expect(counted.contains("Preserves grouped per-outer shape")).to_equal(false)  # oracle: a count has no grouped shape
expect(counted.contains("output match count k")).to_equal(false)  # oracle: a bound without k says nothing about k
expect(counted).to_contain("Worst-case hash collision caution active under policy 'critical'")  # oracle: a critical policy distrusts unbounded probe chains
```

</details>

#### labels the finding by syntax style and refuses precomputation that changes what is observed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Advise a functional scan and an imperative scan
   - Expected: f_advice.finding.rule_code equals `"PERF-ALG-001")  # oracle: the algorithm rule owns nested scans`
   - Expected: f_advice.finding.stable_occurrence_id equals `"PERF-ALG-001:nested_key_join:match_orders:30")  # oracle: occurrence id is r... (full value in folded executable source)`
   - Expected: f_advice.finding.tier equals `PerfAnalysisTier.T2Compositional)  # oracle: the join needs the compositional... (full value in folded executable source)`
   - Expected: f_advice.candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: a redesign is never auto-applied`
   - Expected: f_advice.candidate.rule_id equals `"PERF-ALG-001")  # oracle: an offered candidate keeps the algorithm rule`
   - Expected: f_advice.candidate.fix_kind equals `PerfFixKind.AlgorithmChange)  # oracle: the fix changes the algorithm`
   - Expected: ad_obligation(f_advice.candidate, SafetyObligationKind.OutputShapeDuplicates) equals `"open: verify hash/equality law, duplicate bucket ordering, and O(distinct_ke... (full value in folded executable source)`
- Mutate the inputs during traversal, then give the key extraction effects, then both
   - Expected: m_advice.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: an index built up front would se... (full value in folded executable source)`
   - Expected: m_advice.candidate.rule_id equals `"PERF-FIX-001")  # oracle: a refused fix is reported under the refusal rule`
- Blank the revision, then the dependency fingerprint
   - Expected: ad_obligation(ad_join_advice(no_rev).candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank revision is unverifiable`
   - Expected: ad_obligation(ad_join_advice(no_dep).candidate, SafetyObligationKind.RevisionCurrency) equals `"open: missing revision metadata")  # oracle: a blank fingerprint is unverifi... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Advise a functional scan and an imperative scan")
var functional = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
functional.syntax_style = NestedScanSyntaxStyle.FunctionalMapFilter
val f_advice = ad_join_advice(functional)
expect(f_advice.finding.message).to_start_with("Nested key-matching scan in functional .map(...filter(...)...) pipeline performs O(n * m)")  # oracle: the style label names the functional form
expect(f_advice.finding.rule_code).to_equal("PERF-ALG-001")  # oracle: the algorithm rule owns nested scans
expect(f_advice.finding.stable_occurrence_id).to_equal("PERF-ALG-001:nested_key_join:match_orders:30")  # oracle: occurrence id is rule, kind, function and span line
expect(f_advice.finding.tier).to_equal(PerfAnalysisTier.T2Compositional)  # oracle: the join needs the compositional tier
expect(ad_join_advice(ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")).finding.message).to_contain("nested loop traversal")  # oracle: the imperative form is labelled a nested loop
expect(f_advice.candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: a redesign is never auto-applied
expect(f_advice.candidate.rule_id).to_equal("PERF-ALG-001")  # oracle: an offered candidate keeps the algorithm rule
expect(f_advice.candidate.fix_kind).to_equal(PerfFixKind.AlgorithmChange)  # oracle: the fix changes the algorithm
expect(ad_obligation(f_advice.candidate, SafetyObligationKind.OutputShapeDuplicates)).to_equal("open: verify hash/equality law, duplicate bucket ordering, and O(distinct_keys) memory")  # oracle: the primary gap is shape, duplicates and memory
step("Mutate the inputs during traversal, then give the key extraction effects, then both")
var mutated = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
mutated.inputs_mutated_during_traversal = true
val m_advice = ad_join_advice(mutated)
expect(m_advice.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: an index built up front would see different elements
expect(m_advice.candidate.rule_id).to_equal("PERF-FIX-001")  # oracle: a refused fix is reported under the refusal rule
expect(m_advice.candidate.disabled_reason.unwrap()).to_contain("mutated during traversal")  # oracle: the reason names the mutation
var effects = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
effects.key_extraction_has_effects = true
expect(ad_join_advice(effects).candidate.disabled_reason.unwrap()).to_contain("n*m to n+m")  # oracle: effects run n+m times instead of n*m times
var both = mutated
both.key_extraction_has_effects = true
expect(ad_join_advice(both).candidate.disabled_reason.unwrap()).to_contain("mutated during traversal")  # oracle: mutation is reported before effects
step("Blank the revision, then the dependency fingerprint")
var no_rev = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
no_rev.semantic_revision = ""
expect(ad_obligation(ad_join_advice(no_rev).candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank revision is unverifiable
var no_dep = ad_join(JoinResultShapeKind.GroupedPerOuter, "moderate")
no_dep.dependency_fingerprint = ""
expect(ad_obligation(ad_join_advice(no_dep).candidate, SafetyObligationKind.RevisionCurrency)).to_equal("open: missing revision metadata")  # oracle: a blank fingerprint is unverifiable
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

- `REQ-010`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `d9d543cf3bc605bf623e3765be41ed188573b17d711ad4bdf5c754c942024e5b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `d9d543cf3bc605bf623e3765be41ed188573b17d711ad4bdf5c754c942024e5b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `d9d543cf3bc605bf623e3765be41ed188573b17d711ad4bdf5c754c942024e5b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/compiler/semantics/algorithm_redesign_advisor_descriptors_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/algorithm_redesign_advisor_descriptors_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/algorithm_redesign_advisor_descriptors_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
<!-- sspec-maintain:scorecard:end -->
