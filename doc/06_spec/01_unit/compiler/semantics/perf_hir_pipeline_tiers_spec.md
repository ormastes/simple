# perf_hir_pipeline_tiers_spec

> Executable specification of the tiered HIR performance analysis pipeline in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_hir_pipeline_tiers_spec

Executable specification of the tiered HIR performance analysis pipeline in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the tiered HIR performance analysis pipeline in
`src/compiler/35.semantics/perf/perf_hir_pipeline_v1.spl`. One read-only typed
`HirFunction` goes through up to four tiers: T0 does nothing, T1 recognizes
loop idioms, checks their 13 safety obligations and looks for growing
accumulators and repeated lazy views, T2 adds the cost summary, nested key-join
redesigns and declared resource contracts, and T3 offers the summary to an
optional deep plugin. Audience: owners of `src/compiler/35.semantics/perf/`
and of the lint profiles (`perf-fast`, `perf`, `perf-deep`) that choose a tier.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.spl`.
Scenarios run the pipeline over three small functions (a map loop, a nested
scan, and an unbounded while loop) and read which parts of the result each tier
fills in: summary, idiom candidates, contract checks, findings, and whether the
deep plugin ran.

## Compatibility and limitations
This spec covers the single-function entry point. Contracts of other functions
in the request are ignored, and a contract that is verified produces no finding.
Rule codes of contract findings come from the contract verifier, which is
specified separately.

## Verification guidance and troubleshooting
A summary at T1, or findings at T0, means a tier gate moved. A contract finding
missing for a refuted contract means the verdict or rule code check changed.

## Scenarios

### pipeline tiers T0 and T1

#### does nothing at T0 and no cost work at T1

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run the map function at T0, then T1
   - Expected: t0.summary.? is false
   - Expected: t0.idiom_candidates.len() + t0.findings.len() + t0.contract_checks.len() equals `0)  # oracle: T0 produces nothing at all`
   - Expected: t0.invoked_deep_plugin is false
   - Expected: t0.tier equals `PerfAnalysisTier.T0ExistingFacts)  # oracle: the result echoes the requested ... (full value in folded executable source)`
   - Expected: t1.summary.? is false
   - Expected: t1.idiom_candidates.len() equals `1)  # oracle: the map loop is recognized`
   - Expected: t1.idiom_candidates[0].applicability equals `PerfFixApplicability.VerifiedSafe)  # oracle: a fresh local builder with a cl... (full value in folded executable source)`
   - Expected: pl_codes(t1) equals `"PERF-STYLE-001")  # oracle: the only finding is the style hint`
   - Expected: t1.contract_checks.len() equals `0)  # oracle: contracts are a T2 concern`
- Run T1 on a nogc function
   - Expected: nogc.idiom_candidates[0].applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: a closure adapter in a nogc f... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-005 REQ-016
step("Run the map function at T0, then T1")
val t0 = run_hir_perf_analysis_pipeline_v1(pl_request(pl_map_fn(""), PerfAnalysisTier.T0ExistingFacts))
expect(t0.summary.?).to_equal(false)  # oracle: T0 builds no summary
expect(t0.idiom_candidates.len() + t0.findings.len() + t0.contract_checks.len()).to_equal(0)  # oracle: T0 produces nothing at all
expect(t0.invoked_deep_plugin).to_equal(false)  # oracle: and never reaches a plugin
expect(t0.tier).to_equal(PerfAnalysisTier.T0ExistingFacts)  # oracle: the result echoes the requested tier
val t1 = run_hir_perf_analysis_pipeline_v1(pl_request(pl_map_fn(""), PerfAnalysisTier.T1FastLocal))
expect(t1.summary.?).to_equal(false)  # oracle: T1 is local and builds no cost summary
expect(t1.idiom_candidates.len()).to_equal(1)  # oracle: the map loop is recognized
expect(t1.idiom_candidates[0].applicability).to_equal(PerfFixApplicability.VerifiedSafe)  # oracle: a fresh local builder with a clean body is safe to rewrite
expect(pl_codes(t1)).to_equal("PERF-STYLE-001")  # oracle: the only finding is the style hint
expect(t1.contract_checks.len()).to_equal(0)  # oracle: contracts are a T2 concern
step("Run T1 on a nogc function")
val nogc = run_hir_perf_analysis_pipeline_v1(pl_request(pl_map_fn("nogc"), PerfAnalysisTier.T1FastLocal))
expect(nogc.idiom_candidates[0].applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: a closure adapter in a nogc function is a policy question, not a mechanical fix
```

</details>

#### reports growing accumulators and repeated lazy views at T1

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run T1 on a loop that rebuilds its accumulator
   - Expected: pl_codes(growing) equals `"PERF-STYLE-001,PERF-ALLOC-001")  # oracle: the loop is also recognized as an... (full value in folded executable source)`
- Run T1 on a view that is enumerated twice
   - Expected: pl_codes(twice) equals `"PERF-COST-001,PERF-ALLOC-001")  # oracle: both findings of the repeated view... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Run T1 on a loop that rebuilds its accumulator")
val acc = pl_named(15, "acc")
val item = pl_named(16, "item")
val concat = pl_expr(HirExprKind.Binary(HirBinOp.Concat, acc, pl_expr(HirExprKind.ArrayLit([item], None))))
val assign = HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: pl_span(3))
val loop = pl_stmt(pl_expr(HirExprKind.For(SymbolId(id: 16), pl_named(14, "items"), pl_block([assign]), None)))
val let_acc = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 15), pl_arr(), pl_expr(HirExprKind.ArrayLit([], None))), span: pl_span(1))
val growing = run_hir_perf_analysis_pipeline_v1(pl_request(pl_fn("rebuild", "", pl_block([let_acc, loop])), PerfAnalysisTier.T1FastLocal))
expect(pl_codes(growing)).to_equal("PERF-STYLE-001,PERF-ALLOC-001")  # oracle: the loop is also recognized as an ordered fold, so the style hint comes first and copying the accumulator is reported as an allocation problem
step("Run T1 on a view that is enumerated twice")
val view_let = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 22), pl_arr(), pl_expr(HirExprKind.MethodCall(pl_named(14, "items"), "iter", [], MethodResolution.Unresolved))), span: pl_span(2))
val use_a = pl_stmt(pl_expr(HirExprKind.MethodCall(pl_named(22, "lazy"), "collect", [], MethodResolution.Unresolved)))
val twice = run_hir_perf_analysis_pipeline_v1(pl_request(pl_fn("reuse", "", pl_block([view_let, use_a, use_a])), PerfAnalysisTier.T1FastLocal))
expect(pl_codes(twice)).to_equal("PERF-COST-001,PERF-ALLOC-001")  # oracle: both findings of the repeated view are passed through, cost first
```

</details>

### pipeline tier T2

#### adds the cost summary and nested-scan findings

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run the map function at T2
   - Expected: t2.summary.? is true
   - Expected: t2.summary.unwrap().resource_bounds[0].rendered_expression equals `"items.length + 2")  # oracle: one append per element plus the let and the ta... (full value in folded executable source)`
   - Expected: t2.invoked_deep_plugin is false
   - Expected: t2.idiom_candidates.len() equals `1)  # oracle: the T1 candidates are still reported`
- Run the nested scan at T2
   - Expected: nested.summary.unwrap().resource_bounds[0].rendered_expression equals `"items.length*items.length*items.length")  # oracle: the probe is itself a li... (full value in folded executable source)`
   - Expected: pl_codes(nested) equals `"PERF-COST-001")  # oracle: the repeated scan is reported once by the cost su... (full value in folded executable source)`
- Use a different complexity policy
   - Expected: run_hir_perf_analysis_pipeline_v1(robust).summary.? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-019
step("Run the map function at T2")
val t2 = run_hir_perf_analysis_pipeline_v1(pl_request(pl_map_fn(""), PerfAnalysisTier.T2Compositional))
expect(t2.summary.?).to_equal(true)  # oracle: T2 builds a cost summary
expect(t2.summary.unwrap().resource_bounds[0].rendered_expression).to_equal("items.length + 2")  # oracle: one append per element plus the let and the tail value, two constant steps
expect(t2.invoked_deep_plugin).to_equal(false)  # oracle: T2 never reaches the deep plugin
expect(t2.idiom_candidates.len()).to_equal(1)  # oracle: the T1 candidates are still reported
step("Run the nested scan at T2")
val nested = run_hir_perf_analysis_pipeline_v1(pl_request(pl_nested_fn(), PerfAnalysisTier.T2Compositional))
expect(nested.summary.unwrap().resource_bounds[0].rendered_expression).to_equal("items.length*items.length*items.length")  # oracle: the probe is itself a linear scan, so two nested loops around it are cubic
expect(pl_codes(nested)).to_equal("PERF-COST-001")  # oracle: the repeated scan is reported once by the cost summary
step("Use a different complexity policy")
var robust = pl_request(pl_nested_fn(), PerfAnalysisTier.T2Compositional)
robust.complexity_policy = "robust"
expect(run_hir_perf_analysis_pipeline_v1(robust).summary.?).to_equal(true)  # oracle: the policy only steers redesign advice, not whether a summary is built
```

</details>

#### checks declared contracts for the analyzed function only

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Declare a linear contract on a linear function, a linear contract on a quadratic function, and one on an unbounded loop
   - Expected: verified.contract_checks.len() equals `1)  # oracle: the contract for this function is checked`
   - Expected: verified.contract_checks[0].verdict equals `ContractVerificationVerdict.Verified)  # oracle: a linear bound satisfies a l... (full value in folded executable source)`
   - Expected: pl_codes(verified) equals `"PERF-STYLE-001")  # oracle: a verified contract adds no finding`
   - Expected: refuted.contract_checks[0].verdict equals `ContractVerificationVerdict.Refuted)  # oracle: an exact quadratic bound refu... (full value in folded executable source)`
   - Expected: refuted.findings[refuted.findings.len() - 1].rule_code equals `"PERF-CONTRACT-001")  # oracle: the refutation is the last finding`
   - Expected: refuted.findings[refuted.findings.len() - 1].stable_occurrence_id equals `"PERF-CONTRACT-001@src/pipeline.spl#all_pairs")  # oracle: occurrence id is r... (full value in folded executable source)`
   - Expected: refuted.findings[refuted.findings.len() - 1].tier equals `PerfAnalysisTier.T2Compositional)  # oracle: contract findings are compositional`
   - Expected: refuted.findings[refuted.findings.len() - 1].message equals `refuted.contract_checks[0].explanation)  # oracle: the message is the verifie... (full value in folded executable source)`
   - Expected: unproved.contract_checks[0].verdict equals `ContractVerificationVerdict.Unproved)  # oracle: an unknown bound can neither... (full value in folded executable source)`
- Declare a contract for another function
   - Expected: run_hir_perf_analysis_pipeline_v1(foreign).contract_checks.len() equals `0)  # oracle: a contract names one function and is ignored for the others`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-020
step("Declare a linear contract on a linear function, a linear contract on a quadratic function, and one on an unbounded loop")
var linear_ok = pl_request(pl_map_fn(""), PerfAnalysisTier.T2Compositional)
linear_ok.contracts = [pl_contract("map_all", 1)]
val verified = run_hir_perf_analysis_pipeline_v1(linear_ok)
expect(verified.contract_checks.len()).to_equal(1)  # oracle: the contract for this function is checked
expect(verified.contract_checks[0].verdict).to_equal(ContractVerificationVerdict.Verified)  # oracle: a linear bound satisfies a linear contract
expect(pl_codes(verified)).to_equal("PERF-STYLE-001")  # oracle: a verified contract adds no finding
var quadratic = pl_request(pl_nested_fn(), PerfAnalysisTier.T2Compositional)
quadratic.contracts = [pl_contract("all_pairs", 1)]
val refuted = run_hir_perf_analysis_pipeline_v1(quadratic)
expect(refuted.contract_checks[0].verdict).to_equal(ContractVerificationVerdict.Refuted)  # oracle: an exact quadratic bound refutes a linear contract
expect(refuted.findings[refuted.findings.len() - 1].rule_code).to_equal("PERF-CONTRACT-001")  # oracle: the refutation is the last finding
expect(refuted.findings[refuted.findings.len() - 1].stable_occurrence_id).to_equal("PERF-CONTRACT-001@src/pipeline.spl#all_pairs")  # oracle: occurrence id is rule, file and function
expect(refuted.findings[refuted.findings.len() - 1].tier).to_equal(PerfAnalysisTier.T2Compositional)  # oracle: contract findings are compositional
expect(refuted.findings[refuted.findings.len() - 1].message).to_equal(refuted.contract_checks[0].explanation)  # oracle: the message is the verifier's explanation
var unbounded = pl_request(pl_while_fn(), PerfAnalysisTier.T2Compositional)
unbounded.contracts = [pl_contract("spin_forever", 1)]
val unproved = run_hir_perf_analysis_pipeline_v1(unbounded)
expect(unproved.contract_checks[0].verdict).to_equal(ContractVerificationVerdict.Unproved)  # oracle: an unknown bound can neither verify nor refute
expect(pl_codes(unproved)).to_contain("PERF-CONTRACT-002")  # oracle: unproved contracts are reported under their own rule
step("Declare a contract for another function")
var foreign = pl_request(pl_map_fn(""), PerfAnalysisTier.T2Compositional)
foreign.contracts = [pl_contract("someone_else", 1)]
expect(run_hir_perf_analysis_pipeline_v1(foreign).contract_checks.len()).to_equal(0)  # oracle: a contract names one function and is ignored for the others
```

</details>

### pipeline tier T3

#### offers the summary to the deep plugin only when one is installed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run T3 with no plugin, with a matching plugin, cancelled, and with a mismatched plugin
   - Expected: none.invoked_deep_plugin is false
   - Expected: none.summary.? is true
   - Expected: ran.invoked_deep_plugin is true
   - Expected: ran.summary.unwrap().resource_bounds[0].status equals `AnalysisResultStatus.Complete)  # oracle: the refined summary is complete`
   - Expected: stopped.summary.unwrap().resource_bounds[0].status equals `AnalysisResultStatus.Cancelled)  # oracle: a cancelled request leaves cancell... (full value in folded executable source)`
   - Expected: unknown.summary.unwrap().resource_bounds[0].status equals `AnalysisResultStatus.Unknown)  # oracle: a mismatched plugin makes the summar... (full value in folded executable source)`
- Run T4, which includes everything T3 does
   - Expected: t4.invoked_deep_plugin is true
   - Expected: t4.tier equals `PerfAnalysisTier.T4Empirical)  # oracle: the result echoes the requested tier`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-019
step("Run T3 with no plugin, with a matching plugin, cancelled, and with a mismatched plugin")
val none = run_hir_perf_analysis_pipeline_v1(pl_request(pl_map_fn(""), PerfAnalysisTier.T3DeepOptional))
expect(none.invoked_deep_plugin).to_equal(false)  # oracle: with no plugin T3 behaves like T2
expect(none.summary.?).to_equal(true)  # oracle: and still has a summary
var matching = pl_request(pl_map_fn(""), PerfAnalysisTier.T3DeepOptional)
matching.deep_hook = Some(pl_plugin())
val ran = run_hir_perf_analysis_pipeline_v1(matching)
expect(ran.invoked_deep_plugin).to_equal(true)  # oracle: a matching plugin is invoked
expect(ran.summary.unwrap().resource_bounds[0].status).to_equal(AnalysisResultStatus.Complete)  # oracle: the refined summary is complete
var cancelled = matching
cancelled.cancelled = true
val stopped = run_hir_perf_analysis_pipeline_v1(cancelled)
expect(stopped.summary.unwrap().resource_bounds[0].status).to_equal(AnalysisResultStatus.Cancelled)  # oracle: a cancelled request leaves cancelled bounds
expect(pl_codes(stopped)).to_contain("PERF-ANALYSIS-001")  # oracle: the cancellation is reported as a coverage finding
var old = pl_plugin()
old.model_version = "perf-model-v0"
var mismatched = matching
mismatched.deep_hook = Some(old)
val unknown = run_hir_perf_analysis_pipeline_v1(mismatched)
expect(unknown.summary.unwrap().resource_bounds[0].status).to_equal(AnalysisResultStatus.Unknown)  # oracle: a mismatched plugin makes the summary unknown
step("Run T4, which includes everything T3 does")
var empirical = matching
empirical.tier = PerfAnalysisTier.T4Empirical
val t4 = run_hir_perf_analysis_pipeline_v1(empirical)
expect(t4.invoked_deep_plugin).to_equal(true)  # oracle: the empirical tier is above the deep tier and runs the plugin too
expect(t4.tier).to_equal(PerfAnalysisTier.T4Empirical)  # oracle: the result echoes the requested tier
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

- `REQ-005`
- `REQ-016`
- `REQ-010`
- `REQ-019`
- `REQ-020`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2a2d4b898ce1b7ca27e9f901a2f49d59628e72a861b3e0ce80a1b13e905e0ac7`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2a2d4b898ce1b7ca27e9f901a2f49d59628e72a861b3e0ce80a1b13e905e0ac7`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2a2d4b898ce1b7ca27e9f901a2f49d59628e72a861b3e0ce80a1b13e905e0ac7`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_hir_pipeline_tiers_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
