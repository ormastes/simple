# perf_deep_analyzer_hook_spec

> Executable specification of the optional deep analyzer hook in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_deep_analyzer_hook_spec

Executable specification of the optional deep analyzer hook in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the optional deep analyzer hook in
`src/compiler/35.semantics/perf/deep_analyzer_hook_v1.spl`. The T3 tier may
refine a function's cost summary through a plugin, but a normal compile and a
bootstrap run must pay nothing for it: no plugin means no allocation and no
solver step. A cancelled or over-budget analysis keeps a conservative bound and
marks it cancelled, a plugin whose versions or configuration do not match the
summary downgrades it to unknown, and a plugin never writes source and never
grants a verified-safe fix. Audience: owners of
`src/compiler/35.semantics/perf/` and of the plugin packaging.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.spl`.
Scenarios summarize a small model with an unproved two-pointer scan, then hand
that summary to the hook with one request field changed at a time.

## Compatibility and limitations
The difference-constraint solver here only proves one pattern: a monotone
two-pointer scan whose invariant the structural summarizer left unproved.
Static and dynamic plugin packaging must produce the same semantic summary when
versions and configuration match.

## Verification guidance and troubleshooting
An outcome with plugin allocations on a request that should be free means the
no-plugin or wrong-tier guard moved. A refined summary that differs between
packagings means the semantic equality check no longer ignores packaging.

## Scenarios

### optional deep analysis: free paths

#### costs nothing without a plugin or below the deep tier

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run with no plugin, then with a plugin at the compositional tier
   - Expected: default_deep_analyzer_hook_v1().? is false
   - Expected: dh_free(no_plugin) is true
   - Expected: no_plugin.status equals `AnalysisResultStatus.Complete)  # oracle: the unrefined outcome is complete`
   - Expected: dh_work(no_plugin.summary) equals `dh_work(base))  # oracle: the summary is returned untouched`
   - Expected: dh_free(skipped) is true
   - Expected: skipped.summary.implementation_digest equals `base.implementation_digest)  # oracle: the summary is returned untouched`
   - Expected: dh_free(run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.RecurrenceBound)), empirical)) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-019
step("Run with no plugin, then with a plugin at the compositional tier")
expect(default_deep_analyzer_hook_v1().?).to_equal(false)  # oracle: the default hook is no plugin at all
val base = dh_loose()
val no_plugin = run_optional_deep_analysis_v1(default_deep_analyzer_hook_v1(), dh_request(base))
expect(dh_free(no_plugin)).to_equal(true)  # oracle: no plugin means no invocation, no allocation, no solver step and no finding
expect(no_plugin.status).to_equal(AnalysisResultStatus.Complete)  # oracle: the unrefined outcome is complete
expect(dh_work(no_plugin.summary)).to_equal(dh_work(base))  # oracle: the summary is returned untouched
var wrong_tier = dh_request(base)
wrong_tier.tier = PerfAnalysisTier.T2Compositional
val skipped = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), wrong_tier)
expect(dh_free(skipped)).to_equal(true)  # oracle: a plugin is never consulted below the deep tier
expect(skipped.summary.implementation_digest).to_equal(base.implementation_digest)  # oracle: the summary is returned untouched
var empirical = dh_request(base)
empirical.tier = PerfAnalysisTier.T4Empirical
expect(dh_free(run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.RecurrenceBound)), empirical))).to_equal(true)  # oracle: only the exact deep tier invokes the plugin, the empirical tier does not
```

</details>

### optional deep analysis: cancellation

#### keeps a conservative cancelled bound when cancelled or out of budget

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Cancel, then exhaust the time budget, the step budget, and the plugin's per-step cost
   - Expected: out.status equals `AnalysisResultStatus.Cancelled)  # oracle: every exhaustion cause cancels`
   - Expected: out.invoked_plugin is true
   - Expected: out.plugin_allocations + out.solver_steps_used + out.source_writes_performed + out.verified_safe_fixes_granted equals `0)  # oracle: a cancelled run does no work and grants nothing`
   - Expected: out.summary.resource_bounds[0].status equals `AnalysisResultStatus.Cancelled)  # oracle: every bound is marked cancelled`
   - Expected: out.summary.resource_bounds[0].relation equals `BoundRelation.UpperBound)  # oracle: a cancelled bound is only an upper bound`
   - Expected: dh_work(out.summary) equals `dh_work(base))  # oracle: the conservative expression is kept`
   - Expected: out.coverage_finding.unwrap().stable_occurrence_id equals `"scan:PERF-ANALYSIS-001:deep_cancelled")  # oracle: the cancellation is reported`
   - Expected: out.coverage_finding.unwrap().tier equals `PerfAnalysisTier.T3DeepOptional)  # oracle: at the deep tier`
- Run exactly at the limits
   - Expected: run_optional_deep_analysis_v1(plugin, at_limit).status equals `AnalysisResultStatus.Complete)  # oracle: a plugin step cost equal to the bud... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-019
step("Cancel, then exhaust the time budget, the step budget, and the plugin's per-step cost")
val base = dh_loose()
val plugin = Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound))
var cancelled = dh_request(base)
cancelled.cancelled = true
var no_time = dh_request(base)
no_time.budget_ms = 0
var no_steps = dh_request(base)
no_steps.max_solver_steps = 0
var slow_plugin = dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)
slow_plugin.simulated_step_cost_ms = 51
val causes: [(DeepAnalyzerRequestV1, Option<DeepAnalyzerPluginV1>)] = [
    (cancelled, plugin), (no_time, plugin), (no_steps, plugin), (dh_request(base), Some(slow_plugin))
]
for pair in causes:
    val out = run_optional_deep_analysis_v1(pair.1, pair.0)
    expect(out.status).to_equal(AnalysisResultStatus.Cancelled)  # oracle: every exhaustion cause cancels
    expect(out.invoked_plugin).to_equal(true)  # oracle: the plugin was reached before it gave up
    expect(out.plugin_allocations + out.solver_steps_used + out.source_writes_performed + out.verified_safe_fixes_granted).to_equal(0)  # oracle: a cancelled run does no work and grants nothing
    expect(out.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Cancelled)  # oracle: every bound is marked cancelled
    expect(out.summary.resource_bounds[0].relation).to_equal(BoundRelation.UpperBound)  # oracle: a cancelled bound is only an upper bound
    expect(dh_work(out.summary)).to_equal(dh_work(base))  # oracle: the conservative expression is kept
    expect(out.coverage_finding.unwrap().stable_occurrence_id).to_equal("scan:PERF-ANALYSIS-001:deep_cancelled")  # oracle: the cancellation is reported
    expect(out.coverage_finding.unwrap().tier).to_equal(PerfAnalysisTier.T3DeepOptional)  # oracle: at the deep tier
    expect(out.summary.implementation_digest).to_not_equal(base.implementation_digest)  # oracle: the cancelled summary has its own digest
step("Run exactly at the limits")
var at_limit = dh_request(base)
at_limit.budget_ms = 1
at_limit.max_solver_steps = 1
expect(run_optional_deep_analysis_v1(plugin, at_limit).status).to_equal(AnalysisResultStatus.Complete)  # oracle: a plugin step cost equal to the budget still fits
```

</details>

### optional deep analysis: version and configuration

#### downgrades to unknown when the plugin does not match the summary

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Mismatch the plugin's model version, analyzer version, and supported configuration
   - Expected: out.status equals `AnalysisResultStatus.Unknown)  # oracle: a mismatched plugin proves nothing`
   - Expected: dh_work(out.summary) equals `"unknown(deep_plugin_version_or_config_mismatch)")  # oracle: the work bound ... (full value in folded executable source)`
   - Expected: out.summary.unresolved_terms equals `["deep_plugin_version_or_config_mismatch"])  # oracle: the reason is listed`
   - Expected: out.summary.resource_bounds.len() equals `1)  # oracle: only the work bound remains`
   - Expected: out.coverage_finding.unwrap().stable_occurrence_id equals `"scan:PERF-ANALYSIS-001:deep_version_mismatch")  # oracle: the downgrade is r... (full value in folded executable source)`
   - Expected: out.plugin_allocations + out.verified_safe_fixes_granted equals `0)  # oracle: nothing was allocated and no fix was granted`
- Mismatch the request's configuration fingerprint instead
   - Expected: run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), request).status equals `AnalysisResultStatus.Unknown)  # oracle: the plugin supports one configuratio... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Mismatch the plugin's model version, analyzer version, and supported configuration")
val base = dh_loose()
var old_model = dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)
old_model.model_version = "perf-model-v0"
var old_analyzer = dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)
old_analyzer.analyzer_version = "perf-analyzer-0.9"
var other_config = dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)
other_config.supported_config_fingerprint = "cfg-other"
for plugin in [old_model, old_analyzer, other_config]:
    val out = run_optional_deep_analysis_v1(Some(plugin), dh_request(base))
    expect(out.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: a mismatched plugin proves nothing
    expect(dh_work(out.summary)).to_equal("unknown(deep_plugin_version_or_config_mismatch)")  # oracle: the work bound is replaced by an explicit unknown
    expect(out.summary.unresolved_terms).to_equal(["deep_plugin_version_or_config_mismatch"])  # oracle: the reason is listed
    expect(out.summary.resource_bounds.len()).to_equal(1)  # oracle: only the work bound remains
    expect(out.coverage_finding.unwrap().stable_occurrence_id).to_equal("scan:PERF-ANALYSIS-001:deep_version_mismatch")  # oracle: the downgrade is reported
    expect(out.plugin_allocations + out.verified_safe_fixes_granted).to_equal(0)  # oracle: nothing was allocated and no fix was granted
step("Mismatch the request's configuration fingerprint instead")
var request = dh_request(base)
request.configuration_fingerprint = "cfg-changed"
expect(run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), request).status).to_equal(AnalysisResultStatus.Unknown)  # oracle: the plugin supports one configuration fingerprint only
```

</details>

### optional deep analysis: refinement

#### proves the two-pointer scan linear with the difference-constraint solver

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Refine a summary whose two-pointer invariant was left unproved
   - Expected: dh_work(base) equals `"n*m")  # oracle: the structural summary only knows the product`
   - Expected: out.status equals `AnalysisResultStatus.Complete)  # oracle: the refinement completed`
   - Expected: dh_work(out.summary) equals `"2*n")  # oracle: the proven bound is linear in the first size parameter`
   - Expected: out.summary.resource_bounds[0].relation equals `BoundRelation.TightBound)  # oracle: the amortized bound is tight`
   - Expected: out.summary.resource_bounds[0].regime equals `BoundRegime.Amortized)  # oracle: and amortized`
   - Expected: out.summary.resource_bounds[0].status equals `AnalysisResultStatus.Complete)  # oracle: and complete`
   - Expected: out.summary.assumptions equals `["monotone_inner_pointer_non_resetting"])  # oracle: the summary now assumes ... (full value in folded executable source)`
   - Expected: out.plugin_allocations equals `1)  # oracle: one plugin allocation`
   - Expected: out.solver_steps_used equals `1)  # oracle: one bound was refined`
   - Expected: out.source_writes_performed equals `0)  # oracle: the plugin never writes source`
   - Expected: out.verified_safe_fixes_granted equals `0)  # oracle: and never grants a verified-safe fix`
   - Expected: out.coverage_finding.? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016 REQ-019
step("Refine a summary whose two-pointer invariant was left unproved")
val base = dh_loose()
expect(dh_work(base)).to_equal("n*m")  # oracle: the structural summary only knows the product
val out = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), dh_request(base))
expect(out.status).to_equal(AnalysisResultStatus.Complete)  # oracle: the refinement completed
expect(dh_work(out.summary)).to_equal("2*n")  # oracle: the proven bound is linear in the first size parameter
expect(out.summary.resource_bounds[0].relation).to_equal(BoundRelation.TightBound)  # oracle: the amortized bound is tight
expect(out.summary.resource_bounds[0].regime).to_equal(BoundRegime.Amortized)  # oracle: and amortized
expect(out.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Complete)  # oracle: and complete
expect(out.summary.assumptions).to_equal(["monotone_inner_pointer_non_resetting"])  # oracle: the summary now assumes the proven invariant
expect(out.plugin_allocations).to_equal(1)  # oracle: one plugin allocation
expect(out.solver_steps_used).to_equal(1)  # oracle: one bound was refined
expect(out.source_writes_performed).to_equal(0)  # oracle: the plugin never writes source
expect(out.verified_safe_fixes_granted).to_equal(0)  # oracle: and never grants a verified-safe fix
expect(out.coverage_finding.?).to_equal(false)  # oracle: a clean refinement has no finding
expect(out.summary.implementation_digest).to_not_equal(base.implementation_digest)  # oracle: the refined summary is a different summary
```

</details>

#### leaves summaries alone that the solver cannot improve

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run the solver on a summary with no loose invariant
   - Expected: dh_work(untouched.summary) equals `"1")  # oracle: nothing to improve, so the bound is kept`
   - Expected: untouched.solver_steps_used equals `1)  # oracle: a run that refines nothing still counts one step`
   - Expected: untouched.plugin_allocations equals `1)  # oracle: the plugin did run`
- Run the solver on a loose summary that has no size parameters
   - Expected: dh_work(no_size.summary) equals `dh_work(no_params))  # oracle: with no size to bound by, the solver cannot pr... (full value in folded executable source)`
- Run the recurrence solver on a three-bound summary
   - Expected: recurrence.solver_steps_used equals `3)  # oracle: it visits each of the three bounds`
   - Expected: dh_work(recurrence.summary) equals `"n*m")  # oracle: this solver proves nothing yet, so the bound is kept`
- Run a solver on a summary with no bounds
   - Expected: no_bounds.solver_steps_used equals `1)  # oracle: a run with nothing to visit still reports one step`
   - Expected: no_bounds.summary.resource_bounds.len() equals `0)  # oracle: no bounds appear from nowhere`
   - Expected: no_bounds.summary.assumptions equals `plain.assumptions)  # oracle: the assumptions are untouched when there is no ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-016
step("Run the solver on a summary with no loose invariant")
val plain = dh_plain()
val untouched = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), dh_request(plain))
expect(dh_work(untouched.summary)).to_equal("1")  # oracle: nothing to improve, so the bound is kept
expect(untouched.solver_steps_used).to_equal(1)  # oracle: a run that refines nothing still counts one step
expect(untouched.plugin_allocations).to_equal(1)  # oracle: the plugin did run
step("Run the solver on a loose summary that has no size parameters")
var no_params = dh_loose()
no_params.size_parameters = []
val no_size = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), dh_request(no_params))
expect(dh_work(no_size.summary)).to_equal(dh_work(no_params))  # oracle: with no size to bound by, the solver cannot prove linearity
step("Run the recurrence solver on a three-bound summary")
val loose = dh_loose()
val recurrence = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.RecurrenceBound)), dh_request(loose))
expect(recurrence.solver_steps_used).to_equal(3)  # oracle: it visits each of the three bounds
expect(dh_work(recurrence.summary)).to_equal("n*m")  # oracle: this solver proves nothing yet, so the bound is kept
step("Run a solver on a summary with no bounds")
var empty = plain
empty.resource_bounds = []
val no_bounds = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), dh_request(empty))
expect(no_bounds.solver_steps_used).to_equal(1)  # oracle: a run with nothing to visit still reports one step
expect(no_bounds.summary.resource_bounds.len()).to_equal(0)  # oracle: no bounds appear from nowhere
expect(no_bounds.summary.assumptions).to_equal(plain.assumptions)  # oracle: the assumptions are untouched when there is no first bound
```

</details>

### summary semantic equality

#### ignores packaging and compares versions, configuration and the digest

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compare a summary with a copy, then change one field at a time
   - Expected: summaries_semantically_equal_v1(a, b) is true
   - Expected: summaries_semantically_equal_v1(a, other_fn) is false
   - Expected: summaries_semantically_equal_v1(a, other_rev) is false
   - Expected: summaries_semantically_equal_v1(a, other_analyzer) is false
   - Expected: summaries_semantically_equal_v1(a, other_model) is false
   - Expected: summaries_semantically_equal_v1(a, other_config) is false
   - Expected: summaries_semantically_equal_v1(a, other_bound) is false
- Refine the same base with a static and with a dynamic plugin package
   - Expected: summaries_semantically_equal_v1(via_static.summary, via_dynamic.summary) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Compare a summary with a copy, then change one field at a time")
val a = dh_loose()
val b = dh_loose()
expect(summaries_semantically_equal_v1(a, b)).to_equal(true)  # oracle: two summaries of the same model are equal
var other_fn = b
other_fn.function_id = "other"
expect(summaries_semantically_equal_v1(a, other_fn)).to_equal(false)  # oracle: different functions differ
var other_rev = b
other_rev.semantic_revision = "rev-2"
expect(summaries_semantically_equal_v1(a, other_rev)).to_equal(false)  # oracle: different revisions differ
var other_analyzer = b
other_analyzer.analyzer_version = "perf-analyzer-2.0.0"
expect(summaries_semantically_equal_v1(a, other_analyzer)).to_equal(false)  # oracle: different analyzer versions differ
var other_model = b
other_model.model_version = "perf-model-v2"
expect(summaries_semantically_equal_v1(a, other_model)).to_equal(false)  # oracle: different model versions differ
var other_config = b
other_config.configuration_fingerprint = "cfg-other"
expect(summaries_semantically_equal_v1(a, other_config)).to_equal(false)  # oracle: different configurations differ
var other_bound = b
other_bound.resource_bounds[0].rendered_expression = "n"
expect(summaries_semantically_equal_v1(a, other_bound)).to_equal(false)  # oracle: with identical identity fields a different bound still differs through the digest
step("Refine the same base with a static and with a dynamic plugin package")
var dynamic = dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)
dynamic.packaging = DeepPluginPackagingKindV1.DynamicLoaded("libdeep.so", "abi-1")
dynamic.implementation_identity = "impl-dynamic"
val via_static = run_optional_deep_analysis_v1(Some(dh_plugin(DeepSolverKindV1.DifferenceConstraintLoopBound)), dh_request(a))
val via_dynamic = run_optional_deep_analysis_v1(Some(dynamic), dh_request(a))
expect(summaries_semantically_equal_v1(via_static.summary, via_dynamic.summary)).to_equal(true)  # oracle: packaging never changes the semantic summary
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-016`
- `REQ-019`
- `REQ-020`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `97181e8c2f945213bc8bf4a3335941effe60a9bff33df53a5b935f3c9eae0087`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `97181e8c2f945213bc8bf4a3335941effe60a9bff33df53a5b935f3c9eae0087`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `97181e8c2f945213bc8bf4a3335941effe60a9bff33df53a5b935f3c9eae0087`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_deep_analyzer_hook_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
