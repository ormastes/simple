# perf_cost_summary_model_spec

> Executable specification of the function cost summarizer in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_cost_summary_model_spec

Executable specification of the function cost summarizer in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_cost_summary_model_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the function cost summarizer in
`src/compiler/35.semantics/perf/cost_summary_v1.spl`. A function body is
described either as a structural model (`PerfFunctionModelV1`: steps, branches,
loops of six shapes, calls to summarized callees, callback invocations) or as
typed HIR; the summarizer evaluates it iteratively, composes work and
allocation bounds, substitutes a callee's summary into its call site, and
reports a `PERF-ANALYSIS-001` finding when coverage is incomplete and a
`PERF-COST-001` finding when a scan is repeated inside a traversal.
Audience: owners of `src/compiler/35.semantics/perf/`.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_cost_summary_model_spec.spl`.
Scenarios build small models, summarize them and read the first resource bound
(work) as text, so a failure shows the bound that changed. Callee summaries are
produced by the summarizer itself, never written by hand, except where a
scenario needs a summary with a missing bound.

## Compatibility and limitations
Public behavior only: the module is also being extended with module-level
propagation, which is specified separately. The expression normalizer and the
evidence composition rules are specified in `perf_cost_domain_algebra_spec.spl`.

## Verification guidance and troubleshooting
A changed work text names the node kind whose composition rule moved. A missing
finding means the loop-amplification flag was not carried up from the node that
sets it (a triangular loop, or a linear scan or call below an outer loop).

## Scenarios

### model summarizer: straight-line nodes

#### composes steps, allocation steps, unknown regions and sequences

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize one node of each straight-line kind
   - Expected: cm_body_work([], cm_step(cm_c(3))) equals `"3")  # oracle: a step costs what it says`
   - Expected: cm_body_work([], PerfBodyNodeV1.Seq([], cm_span(2))) equals `"0")  # oracle: an empty sequence does no work`
   - Expected: cm_body_work(["n", "m"], PerfBodyNodeV1.Seq([cm_step(cm_n("n")), cm_step(cm_n("m")), cm_step(cm_c(2))], cm_span(2))) equals `"n + m + 2")  # oracle: sequential work adds in source order`
   - Expected: cm_work(alloc) equals `"1")  # oracle: an allocation step is one unit of work`
   - Expected: alloc.summary.resource_bounds[1].resource equals `PerfResourceDimension.AllocCount)  # oracle: the second bound counts allocations`
   - Expected: alloc.summary.resource_bounds[1].rendered_expression equals `"n")  # oracle: n allocations`
   - Expected: alloc.summary.resource_bounds[2].resource equals `PerfResourceDimension.AllocBytesTotal)  # oracle: the third bound sums alloca... (full value in folded executable source)`
   - Expected: alloc.summary.resource_bounds[2].rendered_expression equals `"64")  # oracle: 64 bytes in total`
   - Expected: two_allocs.summary.resource_bounds[1].rendered_expression equals `"n + 1")  # oracle: allocation counts add across a sequence`
   - Expected: two_allocs.summary.resource_bounds[2].rendered_expression equals `"24")  # oracle: allocated bytes add across a sequence`
   - Expected: two_allocs.nodes_visited equals `3)  # oracle: the sequence and its two children are each visited once`
   - Expected: cm_work(unknown) equals `"unknown(opaque_call)")  # oracle: an unknown region has an unknown cost`
   - Expected: unknown.summary.unresolved_terms equals `["opaque_call"])  # oracle: the reason is listed as an unresolved term`
   - Expected: unknown.summary.resource_bounds[0].status equals `AnalysisResultStatus.Unknown)  # oracle: a bound that is entirely unknown has... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Summarize one node of each straight-line kind")
expect(cm_body_work([], cm_step(cm_c(3)))).to_equal("3")  # oracle: a step costs what it says
expect(cm_body_work([], PerfBodyNodeV1.Seq([], cm_span(2)))).to_equal("0")  # oracle: an empty sequence does no work
expect(cm_body_work(["n", "m"], PerfBodyNodeV1.Seq([cm_step(cm_n("n")), cm_step(cm_n("m")), cm_step(cm_c(2))], cm_span(2)))).to_equal("n + m + 2")  # oracle: sequential work adds in source order
val alloc = cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.AllocStep(cm_n("n"), cm_c(64), cm_span(2))))
expect(cm_work(alloc)).to_equal("1")  # oracle: an allocation step is one unit of work
expect(alloc.summary.resource_bounds[1].resource).to_equal(PerfResourceDimension.AllocCount)  # oracle: the second bound counts allocations
expect(alloc.summary.resource_bounds[1].rendered_expression).to_equal("n")  # oracle: n allocations
expect(alloc.summary.resource_bounds[2].resource).to_equal(PerfResourceDimension.AllocBytesTotal)  # oracle: the third bound sums allocated bytes
expect(alloc.summary.resource_bounds[2].rendered_expression).to_equal("64")  # oracle: 64 bytes in total
val two_allocs = cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([PerfBodyNodeV1.AllocStep(cm_c(1), cm_c(8), cm_span(2)), PerfBodyNodeV1.AllocStep(cm_n("n"), cm_c(16), cm_span(3))], cm_span(2))))
expect(two_allocs.summary.resource_bounds[1].rendered_expression).to_equal("n + 1")  # oracle: allocation counts add across a sequence
expect(two_allocs.summary.resource_bounds[2].rendered_expression).to_equal("24")  # oracle: allocated bytes add across a sequence
expect(two_allocs.nodes_visited).to_equal(3)  # oracle: the sequence and its two children are each visited once
val unknown = cm_run(cm_model("f", [], [], PerfBodyNodeV1.UnknownRegion("opaque_call", cm_span(2))))
expect(cm_work(unknown)).to_equal("unknown(opaque_call)")  # oracle: an unknown region has an unknown cost
expect(unknown.summary.unresolved_terms).to_equal(["opaque_call"])  # oracle: the reason is listed as an unresolved term
expect(unknown.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Unknown)  # oracle: a bound that is entirely unknown has unknown status
```

</details>

#### composes a branch as the condition plus the larger side

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize a branch with different sides and equal sides
   - Expected: cm_body_work(["n", "m"], node) equals `"max(n, m) + 1")  # oracle: the condition is paid once and only the larger si... (full value in folded executable source)`
   - Expected: cm_body_work(["n"], same) equals `"n")  # oracle: equal sides collapse`
   - Expected: allocating.summary.resource_bounds[1].rendered_expression equals `"n")  # oracle: the else side allocates nothing, so the larger side is the al... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Summarize a branch with different sides and equal sides")
val node = PerfBodyNodeV1.Branch(cm_c(1), cm_step(cm_n("n")), cm_step(cm_n("m")), cm_span(2))
expect(cm_body_work(["n", "m"], node)).to_equal("max(n, m) + 1")  # oracle: the condition is paid once and only the larger side runs
val same = PerfBodyNodeV1.Branch(cm_c(0), cm_step(cm_n("n")), cm_step(cm_n("n")), cm_span(2))
expect(cm_body_work(["n"], same)).to_equal("n")  # oracle: equal sides collapse
val allocating = cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Branch(cm_c(1), PerfBodyNodeV1.AllocStep(cm_n("n"), cm_c(8), cm_span(2)), cm_step(cm_c(1)), cm_span(2))))
expect(allocating.summary.resource_bounds[1].rendered_expression).to_equal("n")  # oracle: the else side allocates nothing, so the larger side is the allocating one
```

</details>

#### charges callback invocations by the callback's cost parameter

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Invoke a callback that is a declared cost parameter, and one that is not
   - Expected: cm_work(known) equals `"n*callback:cb.length + 1")  # oracle: one unit plus invocations times the ca... (full value in folded executable source)`
   - Expected: known.summary.callback_cost_parameters equals `["cb"])  # oracle: the declared callback parameter is carried into the summary`
   - Expected: undeclared.summary.unresolved_terms equals `["unresolved_callback_cb"])  # oracle: a callback with no declared cost canno... (full value in folded executable source)`
   - Expected: cm_codes(undeclared) equals `"PERF-ANALYSIS-001")  # oracle: incomplete coverage is reported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Invoke a callback that is a declared cost parameter, and one that is not")
val known = cm_run(cm_model("f", ["n"], ["cb"], PerfBodyNodeV1.CallbackInvoke("cb", cm_n("n"), cm_span(2))))
expect(cm_work(known)).to_equal("n*callback:cb.length + 1")  # oracle: one unit plus invocations times the callback's cost variable
expect(known.summary.callback_cost_parameters).to_equal(["cb"])  # oracle: the declared callback parameter is carried into the summary
val undeclared = cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.CallbackInvoke("cb", cm_n("n"), cm_span(2))))
expect(undeclared.summary.unresolved_terms).to_equal(["unresolved_callback_cb"])  # oracle: a callback with no declared cost cannot be bounded
expect(cm_codes(undeclared)).to_equal("PERF-ANALYSIS-001")  # oracle: incomplete coverage is reported
```

</details>

### model summarizer: loops

<details>
<summary>Advanced: composes each loop shape</summary>

#### composes each loop shape

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize one loop of each shape around a unit step
   - Expected: cm_body_work(["n"], cm_scan("n", body)) equals `"n")  # oracle: a linear scan runs the body once per element`
   - Expected: cm_body_work([], cm_loop(PerfLoopShapeV1.ConstantTrip(5), cm_step(cm_c(2)))) equals `"10")  # oracle: a constant trip count multiplies the body`
   - Expected: cm_body_work(["n"], cm_loop(PerfLoopShapeV1.TriangularBound(cm_n("n")), body)) equals `"triangular(n)")  # oracle: a dependent inner range sums to a triangular number`
   - Expected: cm_body_work(["n", "m"], cm_loop(PerfLoopShapeV1.MonotoneTwoPointer(cm_n("n"), cm_n("m"), true), body)) equals `"n + m")  # oracle: a proved monotone scan is linear in both pointers`
   - Expected: cm_body_work(["n", "m"], cm_loop(PerfLoopShapeV1.MonotoneTwoPointer(cm_n("n"), cm_n("m"), false), body)) equals `"n*m")  # oracle: an unproved monotone scan is bounded by the product`
   - Expected: cm_body_work(["g", "N"], cm_loop(PerfLoopShapeV1.GroupedElements(cm_n("g"), cm_n("N")), body)) equals `"g.length + N")  # oracle: grouped traversal pays per group and per element`
   - Expected: cm_work(while_res) equals `"unknown(no_bound_proved)")  # oracle: an unbounded loop has an unknown cost`
   - Expected: while_res.summary.resource_bounds[0].status equals `AnalysisResultStatus.Unknown)  # oracle: its status is unknown`
   - Expected: cm_body_work(["n"], cm_scan("n", cm_step(cm_n("n")))) equals `"n*n")  # oracle: a loop around a linear body multiplies the two`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Summarize one loop of each shape around a unit step")
val body = cm_step(cm_c(1))
expect(cm_body_work(["n"], cm_scan("n", body))).to_equal("n")  # oracle: a linear scan runs the body once per element
expect(cm_body_work([], cm_loop(PerfLoopShapeV1.ConstantTrip(5), cm_step(cm_c(2))))).to_equal("10")  # oracle: a constant trip count multiplies the body
expect(cm_body_work(["n"], cm_loop(PerfLoopShapeV1.TriangularBound(cm_n("n")), body))).to_equal("triangular(n)")  # oracle: a dependent inner range sums to a triangular number
expect(cm_body_work(["n", "m"], cm_loop(PerfLoopShapeV1.MonotoneTwoPointer(cm_n("n"), cm_n("m"), true), body))).to_equal("n + m")  # oracle: a proved monotone scan is linear in both pointers
expect(cm_body_work(["n", "m"], cm_loop(PerfLoopShapeV1.MonotoneTwoPointer(cm_n("n"), cm_n("m"), false), body))).to_equal("n*m")  # oracle: an unproved monotone scan is bounded by the product
expect(cm_body_work(["g", "N"], cm_loop(PerfLoopShapeV1.GroupedElements(cm_n("g"), cm_n("N")), body))).to_equal("g.length + N")  # oracle: grouped traversal pays per group and per element
val while_res = cm_run(cm_model("f", [], [], cm_loop(PerfLoopShapeV1.WhileUnbounded("no_bound_proved"), body)))
expect(cm_work(while_res)).to_equal("unknown(no_bound_proved)")  # oracle: an unbounded loop has an unknown cost
expect(while_res.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Unknown)  # oracle: its status is unknown
expect(cm_body_work(["n"], cm_scan("n", cm_step(cm_n("n"))))).to_equal("n*n")  # oracle: a loop around a linear body multiplies the two
```

</details>


</details>

<details>
<summary>Advanced: scales allocation bounds through loops of each shape</summary>

#### scales allocation bounds through loops of each shape

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Allocate once per iteration in each loop shape that scales allocations
   - Expected: linear.summary.resource_bounds[1].rendered_expression equals `"n")  # oracle: one allocation per element`
   - Expected: linear.summary.resource_bounds[2].rendered_expression equals `"8*n")  # oracle: eight bytes per element`
   - Expected: constant.summary.resource_bounds[1].rendered_expression equals `"4")  # oracle: four allocations in four iterations`
   - Expected: tri.summary.resource_bounds[1].rendered_expression equals `"triangular(n)")  # oracle: allocations follow the triangular iteration count`
   - Expected: two_pointer.summary.resource_bounds[1].rendered_expression equals `"1")  # oracle: this shape keeps only the body's own allocation bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Allocate once per iteration in each loop shape that scales allocations")
val alloc = PerfBodyNodeV1.AllocStep(cm_c(1), cm_c(8), cm_span(2))
val linear = cm_run(cm_model("f", ["n"], [], cm_scan("n", alloc)))
expect(linear.summary.resource_bounds[1].rendered_expression).to_equal("n")  # oracle: one allocation per element
expect(linear.summary.resource_bounds[2].rendered_expression).to_equal("8*n")  # oracle: eight bytes per element
val constant = cm_run(cm_model("f", [], [], cm_loop(PerfLoopShapeV1.ConstantTrip(4), alloc)))
expect(constant.summary.resource_bounds[1].rendered_expression).to_equal("4")  # oracle: four allocations in four iterations
val tri = cm_run(cm_model("f", ["n"], [], cm_loop(PerfLoopShapeV1.TriangularBound(cm_n("n")), alloc)))
expect(tri.summary.resource_bounds[1].rendered_expression).to_equal("triangular(n)")  # oracle: allocations follow the triangular iteration count
val two_pointer = cm_run(cm_model("f", ["n", "m"], [], cm_loop(PerfLoopShapeV1.MonotoneTwoPointer(cm_n("n"), cm_n("m"), true), alloc)))
expect(two_pointer.summary.resource_bounds[1].rendered_expression).to_equal("1")  # oracle: this shape keeps only the body's own allocation bound
```

</details>


</details>

<details>
<summary>Advanced: treats a constant loop of at most sixteen trips as not nested</summary>

#### treats a constant loop of at most sixteen trips as not nested

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Scan inside a 16-trip loop, then inside a 17-trip loop
   - Expected: cm_work(small) equals `"16*n*n")  # oracle: sixteen iterations of a quadratic body`
   - Expected: cm_codes(small) equals `"")  # oracle: a loop with at most 16 trips is too small to count as an outer... (full value in folded executable source)`
   - Expected: cm_codes(large) equals `"PERF-COST-001")  # oracle: seventeen trips count as an outer traversal aroun... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Scan inside a 16-trip loop, then inside a 17-trip loop")
val small = cm_run(cm_model("f", ["n"], [], cm_loop(PerfLoopShapeV1.ConstantTrip(16), cm_scan("n", cm_step(cm_n("n"))))))
expect(cm_work(small)).to_equal("16*n*n")  # oracle: sixteen iterations of a quadratic body
expect(cm_codes(small)).to_equal("")  # oracle: a loop with at most 16 trips is too small to count as an outer traversal, so nothing is flagged
val large = cm_run(cm_model("f", ["n"], [], cm_loop(PerfLoopShapeV1.ConstantTrip(17), cm_scan("n", cm_step(cm_n("n"))))))
expect(cm_codes(large)).to_equal("PERF-COST-001")  # oracle: seventeen trips count as an outer traversal around the inner scan
```

</details>


</details>

#### flags a scan repeated inside a traversal and explains the cause

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Scan inside a linear scan
   - Expected: cm_work(nested) equals `"n*m")  # oracle: the inner scan runs once per outer element`
   - Expected: cm_codes(nested) equals `"PERF-COST-001")  # oracle: a repeated full scan is reported`
   - Expected: finding.fix_candidates.len() equals `1)  # oracle: a redesign candidate is offered`
   - Expected: finding.fix_candidates[0].rule_id equals `"PERF-ALG-001")  # oracle: the candidate is an algorithm change`
   - Expected: finding.fix_candidates[0].disabled_reason.unwrap() equals `"algorithm_replacement_requires_key_and_memory_review")  # oracle: it is neve... (full value in folded executable source)`
   - Expected: finding.tier equals `PerfAnalysisTier.T2Compositional)  # oracle: the default configuration runs t... (full value in folded executable source)`
- Run a triangular loop, which amplifies on its own, and a single scan, which does not
   - Expected: cm_codes(tri) equals `"PERF-COST-001")  # oracle: a triangular loop around a linear body is quadrat... (full value in folded executable source)`
   - Expected: roles contains `outer_traversal`
   - Expected: roles contains `inner_scan`
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_step(cm_c(1)))))) equals `"")  # oracle: one scan is not a repeated scan`
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_step(cm_n("n")))))) equals `"")  # oracle: a loop around a linear step is a product but no inner scan was... (full value in folded executable source)`
- Scan inside a loop whose trip count is a constant expression
   - Expected: cm_codes(const_scan) equals `"PERF-COST-001")  # oracle: sizes that are not declared parameters are still ... (full value in folded executable source)`
- Carry the amplification flag through sequences and branches, and nest a scan under a large constant loop
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([tri, plain], cm_span(2))))) equals `"PERF-COST-001")  # oracle: an amplified first child still amplifies the sequ... (full value in folded executable source)`
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([plain, tri], cm_span(2))))) equals `"PERF-COST-001")  # oracle: an amplified later child amplifies the sequence too`
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Branch(cm_c(1), tri, plain, cm_span(2))))) equals `"PERF-COST-001")  # oracle: an amplified then side amplifies the branch`
   - Expected: cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Branch(cm_c(1), plain, tri, cm_span(2))))) equals `"PERF-COST-001")  # oracle: an amplified else side amplifies the branch`
   - Expected: cm_work(under_constant) equals `"20*n")  # oracle: twenty passes over a linear scan`
   - Expected: cm_codes(under_constant) equals `"")  # oracle: the scan is amplified but the total is only linear, so there i... (full value in folded executable source)`
   - Expected: cm_codes(constant_scan) equals `"PERF-COST-001")  # oracle: a scan of a named size under a scan is amplified`
   - Expected: cm_work(fixed_inner) equals `"5*n")  # oracle: a scan of a constant size multiplies the outer bound by tha... (full value in folded executable source)`
   - Expected: cm_codes(fixed_inner) equals `"")  # oracle: a constant-size inner scan is not amplified`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-019
step("Scan inside a linear scan")
val nested = cm_run(cm_model("f", ["n", "m"], [], cm_scan("n", cm_scan("m", cm_step(cm_c(1))))))
expect(cm_work(nested)).to_equal("n*m")  # oracle: the inner scan runs once per outer element
expect(cm_codes(nested)).to_equal("PERF-COST-001")  # oracle: a repeated full scan is reported
val finding = nested.findings[0]
expect(finding.message).to_contain("inferred work upper bound is O(n*m) (n*m)")  # oracle: the message states the Big-O and the exact bound
expect(finding.related_locations.len()).to_be_greater_than(0)  # oracle: the cause chain is attached
expect(finding.fix_candidates.len()).to_equal(1)  # oracle: a redesign candidate is offered
expect(finding.fix_candidates[0].rule_id).to_equal("PERF-ALG-001")  # oracle: the candidate is an algorithm change
expect(finding.fix_candidates[0].disabled_reason.unwrap()).to_equal("algorithm_replacement_requires_key_and_memory_review")  # oracle: it is never offered as a mechanical fix
expect(finding.tier).to_equal(PerfAnalysisTier.T2Compositional)  # oracle: the default configuration runs the compositional tier
step("Run a triangular loop, which amplifies on its own, and a single scan, which does not")
val tri = cm_run(cm_model("f", ["n"], [], cm_loop(PerfLoopShapeV1.TriangularBound(cm_n("n")), cm_step(cm_n("n")))))
expect(cm_codes(tri)).to_equal("PERF-COST-001")  # oracle: a triangular loop around a linear body is quadratic work
var roles: [text] = []
for loc in tri.findings[0].related_locations:
    roles.push(loc.role)
expect(roles.contains("outer_traversal")).to_equal(true)  # oracle: the outer traversal is named as a cause
expect(roles.contains("inner_scan")).to_equal(true)  # oracle: with no callee involved the inner scan is named generically
expect(cm_codes(cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_step(cm_c(1))))))).to_equal("")  # oracle: one scan is not a repeated scan
expect(cm_codes(cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_step(cm_n("n")))))) ).to_equal("")  # oracle: a loop around a linear step is a product but no inner scan was marked, so nothing is flagged
step("Scan inside a loop whose trip count is a constant expression")
val const_scan = cm_run(cm_model("f", [], [], cm_scan("n", cm_scan("m", cm_step(cm_c(1))))))
expect(cm_codes(const_scan)).to_equal("PERF-COST-001")  # oracle: sizes that are not declared parameters are still sizes
step("Carry the amplification flag through sequences and branches, and nest a scan under a large constant loop")
val tri = cm_loop(PerfLoopShapeV1.TriangularBound(cm_n("n")), cm_step(cm_n("n")))
val plain = cm_step(cm_c(1))
expect(cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([tri, plain], cm_span(2)))))).to_equal("PERF-COST-001")  # oracle: an amplified first child still amplifies the sequence
expect(cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([plain, tri], cm_span(2)))))).to_equal("PERF-COST-001")  # oracle: an amplified later child amplifies the sequence too
expect(cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Branch(cm_c(1), tri, plain, cm_span(2)))))).to_equal("PERF-COST-001")  # oracle: an amplified then side amplifies the branch
expect(cm_codes(cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Branch(cm_c(1), plain, tri, cm_span(2)))))).to_equal("PERF-COST-001")  # oracle: an amplified else side amplifies the branch
val under_constant = cm_run(cm_model("f", ["n"], [], cm_loop(PerfLoopShapeV1.ConstantTrip(20), cm_scan("n", plain))))
expect(cm_work(under_constant)).to_equal("20*n")  # oracle: twenty passes over a linear scan
expect(cm_codes(under_constant)).to_equal("")  # oracle: the scan is amplified but the total is only linear, so there is no superlinear risk to report
val constant_scan = cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_scan("m", plain))))
expect(cm_codes(constant_scan)).to_equal("PERF-COST-001")  # oracle: a scan of a named size under a scan is amplified
val fixed_inner = cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_loop(PerfLoopShapeV1.LinearScan(cm_c(5)), plain))))
expect(cm_work(fixed_inner)).to_equal("5*n")  # oracle: a scan of a constant size multiplies the outer bound by that constant
expect(cm_codes(fixed_inner)).to_equal("")  # oracle: a constant-size inner scan is not amplified
```

</details>

### model summarizer: findings for incomplete coverage

#### reports unknown terms as partial or unknown

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Mix a known step with an unknown region, then use the unknown region alone
   - Expected: cm_work(mixed) equals `"n + unknown(x)")  # oracle: the known part is kept next to the unknown part`
   - Expected: mixed.summary.resource_bounds[0].status equals `AnalysisResultStatus.Partial)  # oracle: some terms are known, so the bound i... (full value in folded executable source)`
   - Expected: cm_codes(mixed) equals `"PERF-ANALYSIS-001")  # oracle: incomplete coverage is reported`
   - Expected: mixed.findings[0].message equals `"Incomplete cost coverage in f: unresolved terms [x]")  # oracle: the message... (full value in folded executable source)`
   - Expected: mixed.findings[0].stable_occurrence_id equals `"f:PERF-ANALYSIS-001")  # oracle: one coverage finding per function`
   - Expected: mixed.summary.provenance_root equals `"f:root")  # oracle: the root provenance node is named after the function`
   - Expected: mixed.summary.implementation_digest.len() equals `64)  # oracle: the digest is a SHA-256 hex string`
   - Expected: clean.summary.unresolved_terms equals `[])  # oracle: a fully known body has no unresolved terms`
   - Expected: clean.summary.resource_bounds[0].status equals `AnalysisResultStatus.Complete)  # oracle: and a complete bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Mix a known step with an unknown region, then use the unknown region alone")
val mixed = cm_run(cm_model("f", ["n"], [], PerfBodyNodeV1.Seq([cm_step(cm_n("n")), PerfBodyNodeV1.UnknownRegion("x", cm_span(3))], cm_span(2))))
expect(cm_work(mixed)).to_equal("n + unknown(x)")  # oracle: the known part is kept next to the unknown part
expect(mixed.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Partial)  # oracle: some terms are known, so the bound is partial
expect(cm_codes(mixed)).to_equal("PERF-ANALYSIS-001")  # oracle: incomplete coverage is reported
expect(mixed.findings[0].message).to_equal("Incomplete cost coverage in f: unresolved terms [x]")  # oracle: the message lists the unresolved terms
expect(mixed.findings[0].stable_occurrence_id).to_equal("f:PERF-ANALYSIS-001")  # oracle: one coverage finding per function
expect(mixed.summary.provenance_root).to_equal("f:root")  # oracle: the root provenance node is named after the function
expect(mixed.summary.implementation_digest.len()).to_equal(64)  # oracle: the digest is a SHA-256 hex string
val clean = cm_run(cm_model("f", ["n"], [], cm_step(cm_n("n"))))
expect(clean.summary.unresolved_terms).to_equal([])  # oracle: a fully known body has no unresolved terms
expect(clean.summary.resource_bounds[0].status).to_equal(AnalysisResultStatus.Complete)  # oracle: and a complete bound
```

</details>

#### resolves sizes through declared size relations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Declare n == m and loop over both
   - Expected: cm_work(cm_run(related)) equals `"n*n")  # oracle: with m equal to n the product is a square`
   - Expected: cm_work(cm_run(cm_model("f", ["n", "m"], [], cm_scan("n", cm_step(cm_n("m")))))) equals `"n*m")  # oracle: without the relation the sizes stay distinct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Declare n == m and loop over both")
var related = cm_model("f", ["n", "m"], [], cm_scan("n", cm_step(cm_n("m"))))
related.size_relations = [SizeRelationV1(lhs_var: "m", relation_op: "==", rhs_var: "n")]
expect(cm_work(cm_run(related))).to_equal("n*n")  # oracle: with m equal to n the product is a square
expect(cm_work(cm_run(cm_model("f", ["n", "m"], [], cm_scan("n", cm_step(cm_n("m"))))))).to_equal("n*m")  # oracle: without the relation the sizes stay distinct
```

</details>

### model summarizer: calls to summarized callees

#### substitutes actual sizes into the callee bound and scales by the key cost

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize a linear callee and call it with another size
   - Expected: cm_work(res) equals `"k")  # oracle: the callee's n is replaced by the caller's k`
   - Expected: res.summary.dependency_summary_hashes.len() equals `1)  # oracle: one callee, one dependency hash`
   - Expected: res.summary.dependency_summary_hashes[0] equals `cost_summary_exported_digest_v1(callee.summary))  # oracle: the dependency ha... (full value in folded executable source)`
   - Expected: cm_work(keyed) equals `"3*k")  # oracle: the key operation cost multiplies the substituted bound`
   - Expected: twice.summary.dependency_summary_hashes.len() equals `1)  # oracle: calling the same callee twice records its hash once`
   - Expected: cm_work(twice) equals `"2*k")  # oracle: two calls add up`
   - Expected: two_callees.summary.dependency_summary_hashes.len() equals `2)  # oracle: two callees, two hashes`
   - Expected: role_by_node contains `call_site`
   - Expected: res.summary.provenance_nodes[0].child_ids equals `["g:root"])  # oracle: the call site points at the callee's root provenance`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Summarize a linear callee and call it with another size")
val callee = cm_run(cm_model("g", ["n"], [], cm_scan("n", cm_step(cm_c(1)))))
val callees = cm_with("g", callee)
val call = cm_callee("g", [cm_arg("n", "k")], [], cm_c(1))
val res = summarize_function_model_v1(cm_model("f", ["k"], [], call), callees, default_perf_summarizer_config_v1())
expect(cm_work(res)).to_equal("k")  # oracle: the callee's n is replaced by the caller's k
expect(res.summary.dependency_summary_hashes.len()).to_equal(1)  # oracle: one callee, one dependency hash
expect(res.summary.dependency_summary_hashes[0]).to_equal(cost_summary_exported_digest_v1(callee.summary))  # oracle: the dependency hash is the callee's exported digest
val keyed = summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [], cm_c(3))), callees, default_perf_summarizer_config_v1())
expect(cm_work(keyed)).to_equal("3*k")  # oracle: the key operation cost multiplies the substituted bound
val twice = summarize_function_model_v1(cm_model("f", ["k"], [], PerfBodyNodeV1.Seq([call, call], cm_span(2))), callees, default_perf_summarizer_config_v1())
expect(twice.summary.dependency_summary_hashes.len()).to_equal(1)  # oracle: calling the same callee twice records its hash once
expect(cm_work(twice)).to_equal("2*k")  # oracle: two calls add up
val other = cm_run(cm_model("h", ["n"], [], cm_step(cm_c(2))))
var both_callees = callees
both_callees["h"] = other.summary
val two_callees = summarize_function_model_v1(cm_model("f", ["k"], [], PerfBodyNodeV1.Seq([call, cm_callee("h", [], [], cm_c(1))], cm_span(2))), both_callees, default_perf_summarizer_config_v1())
expect(two_callees.summary.dependency_summary_hashes.len()).to_equal(2)  # oracle: two callees, two hashes
var role_by_node: [text] = []
for pn in res.summary.provenance_nodes:
    role_by_node.push(pn.role)
expect(role_by_node.contains("call_site")).to_equal(true)  # oracle: the call site is recorded in provenance
expect(res.summary.provenance_nodes[0].child_ids).to_equal(["g:root"])  # oracle: the call site points at the callee's root provenance
```

</details>

#### marks calls to unresolved callees and callees without a work bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call a callee that has no summary, and one whose summary has no work bound
   - Expected: cm_work(missing) equals `"unknown(unresolved_callee_ghost)")  # oracle: a callee with no summary is un... (full value in folded executable source)`
   - Expected: missing.summary.unresolved_terms equals `["unresolved_callee_ghost"])  # oracle: the missing callee is listed`
   - Expected: cm_work(no_bound) equals `"unknown(missing_callee_work_g)")  # oracle: a summary with no work bound con... (full value in folded executable source)`
   - Expected: no_bound.summary.provenance_nodes[0].child_ids equals `["g:root"])  # oracle: the callee's provenance root is still linked`
   - Expected: no_root.summary.provenance_nodes[0].child_ids equals `[])  # oracle: a callee with no provenance root adds no link`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Call a callee that has no summary, and one whose summary has no work bound")
val missing = cm_run(cm_model("f", [], [], cm_callee("ghost", [], [], cm_c(1))))
expect(cm_work(missing)).to_equal("unknown(unresolved_callee_ghost)")  # oracle: a callee with no summary is unknown
expect(missing.summary.unresolved_terms).to_equal(["unresolved_callee_ghost"])  # oracle: the missing callee is listed
val callee = cm_run(cm_model("g", ["n"], [], cm_step(cm_n("n"))))
var stripped = callee.summary
stripped.resource_bounds = []
var callees: Dict<text, FunctionCostSummaryV1> = {}
callees["g"] = stripped
val no_bound = summarize_function_model_v1(cm_model("f", [], [], cm_callee("g", [], [], cm_c(1))), callees, default_perf_summarizer_config_v1())
expect(cm_work(no_bound)).to_equal("unknown(missing_callee_work_g)")  # oracle: a summary with no work bound contributes an unknown term
expect(no_bound.summary.provenance_nodes[0].child_ids).to_equal(["g:root"])  # oracle: the callee's provenance root is still linked
stripped.provenance_root = ""
callees["g"] = stripped
val no_root = summarize_function_model_v1(cm_model("f", [], [], cm_callee("g", [], [], cm_c(1))), callees, default_perf_summarizer_config_v1())
expect(no_root.summary.provenance_nodes[0].child_ids).to_equal([])  # oracle: a callee with no provenance root adds no link
```

</details>

<details>
<summary>Advanced: keeps an unknown callee cost visible when called inside a loop</summary>

#### keeps an unknown callee cost visible when called inside a loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call a callee whose work is unknown, outside and inside a loop
   - Expected: cm_work(flat) equals `"unknown(opaque)")  # oracle: outside a loop the call is exactly the callee's... (full value in folded executable source)`
   - Expected: cm_work(looped) equals `"n*(unknown(opaque) + 1)")  # oracle: inside a loop each iteration pays at le... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Call a callee whose work is unknown, outside and inside a loop")
val callee = cm_run(cm_model("g", [], [], PerfBodyNodeV1.UnknownRegion("opaque", cm_span(2))))
val callees = cm_with("g", callee)
val call = cm_callee("g", [], [], cm_c(1))
val flat = summarize_function_model_v1(cm_model("f", [], [], call), callees, default_perf_summarizer_config_v1())
expect(cm_work(flat)).to_equal("unknown(opaque)")  # oracle: outside a loop the call is exactly the callee's unknown cost
val looped = summarize_function_model_v1(cm_model("f", ["n"], [], cm_scan("n", call)), callees, default_perf_summarizer_config_v1())
expect(cm_work(looped)).to_equal("n*(unknown(opaque) + 1)")  # oracle: inside a loop each iteration pays at least the call itself
```

</details>


</details>

#### flags a linear callee called once per element and links the callee's provenance

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call a linear callee inside a scan of another size
   - Expected: cm_work(res) equals `"m*k")  # oracle: m calls of a bound that is linear in k`
   - Expected: cm_codes(res) equals `"PERF-COST-001")  # oracle: a repeated scan hidden in a call is still reported`
   - Expected: roles equals `["outer_traversal", "amplified_call", "outer_loop", "function_summary"])  # o... (full value in folded executable source)`
   - Expected: res.findings[0].related_locations[1].summary_line equals `"per-iteration linear scan in g")  # oracle: the call is described by callee ... (full value in folded executable source)`
- Call a constant-cost callee inside the same scan
   - Expected: cm_codes(flat) equals `"")  # oracle: a constant-cost call inside a loop is not an amplified scan`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-019
step("Call a linear callee inside a scan of another size")
val callee = cm_run(cm_model("g", ["n"], [], cm_scan("n", cm_step(cm_c(1)))))
val callees = cm_with("g", callee)
val body = cm_scan("m", cm_callee("g", [cm_arg("n", "k")], [], cm_c(1)))
val res = summarize_function_model_v1(cm_model("f", ["m", "k"], [], body), callees, default_perf_summarizer_config_v1())
expect(cm_work(res)).to_equal("m*k")  # oracle: m calls of a bound that is linear in k
expect(cm_codes(res)).to_equal("PERF-COST-001")  # oracle: a repeated scan hidden in a call is still reported
var roles: [text] = []
for loc in res.findings[0].related_locations:
    roles.push(loc.role)
expect(roles).to_equal(["outer_traversal", "amplified_call", "outer_loop", "function_summary"])  # oracle: the chain names the outer traversal, the call, then the callee's own loop and summary nodes
expect(res.findings[0].related_locations[1].summary_line).to_equal("per-iteration linear scan in g")  # oracle: the call is described by callee name
step("Call a constant-cost callee inside the same scan")
val cheap = cm_run(cm_model("c", [], [], cm_step(cm_c(1))))
val flat = summarize_function_model_v1(cm_model("f", ["m"], [], cm_scan("m", cm_callee("c", [], [], cm_c(1)))), cm_with("c", cheap), default_perf_summarizer_config_v1())
expect(cm_codes(flat)).to_equal("")  # oracle: a constant-cost call inside a loop is not an amplified scan
```

</details>

#### binds callbacks and merges the sizes they capture

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call a callee that invokes a callback, binding a known cost
   - Expected: cm_work(res) equals `"k*t.length + 1")  # oracle: the callback body cost replaces its cost variable`
   - Expected: names equals `["k", "t"])  # oracle: the size captured by the callback joins the function's... (full value in folded executable source)`
- Bind the same capture twice, and a capture with the same name but another measure
   - Expected: twice.summary.size_parameters.len() equals `2)  # oracle: a repeated capture is not added again`
   - Expected: measured.summary.size_parameters.len() equals `3)  # oracle: the same name with a different measure is a different parameter`
- Bind an unknown callback with and without a stated reason, and bind none
   - Expected: cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [unknown_reason], cm_c(1))), callees, default_perf_summarizer_config_v1())) equals `"k*unknown(dynamic_dispatch) + 1")  # oracle: a stated reason becomes the unk... (full value in folded executable source)`
   - Expected: cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [no_reason], cm_c(1))), callees, default_perf_summarizer_config_v1())) equals `"k*unknown(unknown_callback_cb) + 1")  # oracle: with no reason the term is n... (full value in folded executable source)`
   - Expected: cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [], cm_c(1))), callees, default_perf_summarizer_config_v1())) equals `"k*unknown(unbound_callback_cb) + 1")  # oracle: a callback that was never bo... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Call a callee that invokes a callback, binding a known cost")
val callee = cm_run(cm_model("g", ["n"], ["cb"], PerfBodyNodeV1.CallbackInvoke("cb", cm_n("n"), cm_span(2))))
val callees = cm_with("g", callee)
val known = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: true, body_cost: cm_n("t"), captured_sizes: cm_params(["t"]), unknown_reason: "")
val res = summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [known], cm_c(1))), callees, default_perf_summarizer_config_v1())
expect(cm_work(res)).to_equal("k*t.length + 1")  # oracle: the callback body cost replaces its cost variable
var names: [text] = []
for sp in res.summary.size_parameters:
    names.push(sp.param_name)
expect(names).to_equal(["k", "t"])  # oracle: the size captured by the callback joins the function's size parameters
step("Bind the same capture twice, and a capture with the same name but another measure")
val twice = summarize_function_model_v1(cm_model("f", ["k"], [], PerfBodyNodeV1.Seq([cm_callee("g", [cm_arg("n", "k")], [known], cm_c(1)), cm_callee("g", [cm_arg("n", "k")], [known], cm_c(1))], cm_span(2))), callees, default_perf_summarizer_config_v1())
expect(twice.summary.size_parameters.len()).to_equal(2)  # oracle: a repeated capture is not added again
val bytes_cap = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: true, body_cost: cm_c(1), captured_sizes: [SizeParameterV1(param_name: "t", measure: SizeMeasureKind.ByteLength, canonical_var: "")], unknown_reason: "")
val measured = summarize_function_model_v1(cm_model("f", ["k"], [], PerfBodyNodeV1.Seq([cm_callee("g", [cm_arg("n", "k")], [known], cm_c(1)), cm_callee("g", [cm_arg("n", "k")], [bytes_cap], cm_c(1))], cm_span(2))), callees, default_perf_summarizer_config_v1())
expect(measured.summary.size_parameters.len()).to_equal(3)  # oracle: the same name with a different measure is a different parameter
step("Bind an unknown callback with and without a stated reason, and bind none")
val unknown_reason = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: false, body_cost: cm_c(0), captured_sizes: [], unknown_reason: "dynamic_dispatch")
expect(cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [unknown_reason], cm_c(1))), callees, default_perf_summarizer_config_v1()))).to_equal("k*unknown(dynamic_dispatch) + 1")  # oracle: a stated reason becomes the unknown term, still multiplied by the invocations
val no_reason = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: false, body_cost: cm_c(0), captured_sizes: [], unknown_reason: "")
expect(cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [no_reason], cm_c(1))), callees, default_perf_summarizer_config_v1()))).to_equal("k*unknown(unknown_callback_cb) + 1")  # oracle: with no reason the term is named after the callback
expect(cm_work(summarize_function_model_v1(cm_model("f", ["k"], [], cm_callee("g", [cm_arg("n", "k")], [], cm_c(1))), callees, default_perf_summarizer_config_v1()))).to_equal("k*unknown(unbound_callback_cb) + 1")  # oracle: a callback that was never bound is unbound, not free
```

</details>

### cost substitution at a call site

#### replaces sizes by the actual arguments, by canonical variable and by callback binding

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Substitute into a size, with a direct and a canonical-variable binding
   - Expected: render(cm_n("n"), callee, args, []) equals `"k")  # oracle: a size named by a formal parameter is replaced by the actual`
   - Expected: render(cm_n("N"), canon, args, []) equals `"k")  # oracle: a size named by the parameter's canonical variable is replace... (full value in folded executable source)`
   - Expected: render(cm_n("z"), callee, args, []) equals `"z.length")  # oracle: an unbound size is left as it is`
   - Expected: render(cm_n("N"), canon, [], []) equals `"N")  # oracle: a canonical variable whose parameter has no binding is left a... (full value in folded executable source)`
   - Expected: render(cm_n("N"), canon, canon_other, []) equals `"N")  # oracle: a canonical variable whose parameter is bound to nothing here... (full value in folded executable source)`
   - Expected: render(cm_c(4), callee, args, []) equals `"4")  # oracle: constants pass through`
   - Expected: render(CostExprV1.UnknownTerm("x"), callee, args, []) equals `"unknown(x)")  # oracle: unknown terms pass through`
- Substitute through each composite kind
   - Expected: render(CostExprV1.Add([cm_n("n"), cm_c(1)]), callee, args, []) equals `"k + 1")  # oracle: sums substitute termwise`
   - Expected: render(CostExprV1.Multiply([cm_n("n"), cm_n("n")]), callee, args, []) equals `"k*k")  # oracle: products substitute factorwise`
   - Expected: render(CostExprV1.Maximum([cm_n("n"), cm_c(9)]), callee, args, []) equals `"max(k, 9)")  # oracle: maxima substitute branchwise`
   - Expected: render(CostExprV1.LogBound(cm_n("n")), callee, args, []) equals `"log(k)")  # oracle: log substitutes inside`
   - Expected: render(CostExprV1.TriangularSum(cm_n("n")), callee, args, []) equals `"triangular(k)")  # oracle: a triangular sum substitutes its outer size`
   - Expected: render(CostExprV1.AggregateSize(cm_n("n"), cm_c(2)), callee, args, []) equals `"k + 2")  # oracle: both aggregate parts substitute`
   - Expected: render(CostExprV1.KnownCalleeCost("h", cm_n("n")), callee, args, []) equals `"k")  # oracle: a nested callee cost substitutes inside`
- Substitute callbacks by size prefix and by callback term
   - Expected: render(cb_size, callee, args, [other, known]) equals `"t.length")  # oracle: the first binding with the right name wins and others ... (full value in folded executable source)`
   - Expected: render(cb_size, callee, args, [unknown]) equals `"unknown(why)")  # oracle: an unknown callback with a reason carries the reason`
   - Expected: render(cb_size, callee, args, [bare]) equals `"unknown(unknown_callback_cb)")  # oracle: with no reason it is named after t... (full value in folded executable source)`
   - Expected: render(cb_size, callee, args, [other]) equals `"unknown(unbound_callback_cb)")  # oracle: only bindings for other callbacks ... (full value in folded executable source)`
   - Expected: render(term, callee, args, [known]) equals `"k*t.length")  # oracle: a known callback replaces the term's body with its o... (full value in folded executable source)`
   - Expected: render(term, callee, args, [unknown]) equals `"k*unknown(why)")  # oracle: an unknown callback keeps the invocation count a... (full value in folded executable source)`
   - Expected: render(term, callee, args, [bare]) equals `"k*unknown(unknown_callback_cb)")  # oracle: with no reason the term is named... (full value in folded executable source)`
   - Expected: render(term, callee, args, [other]) equals `"5*k")  # oracle: with no binding for this callback the term keeps its own body`
   - Expected: render(term, callee, args, []) equals `"5*k")  # oracle: with no bindings at all the term is only re-based on the ac... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Substitute into a size, with a direct and a canonical-variable binding")
val callee = cm_run(cm_model("g", ["n"], [], cm_step(cm_c(1)))).summary
var canon = callee
canon.size_parameters = [SizeParameterV1(param_name: "n", measure: SizeMeasureKind.Length, canonical_var: "N")]
val args = [cm_arg("n", "k")]
val render = fn(e: CostExprV1, s: FunctionCostSummaryV1, a: [PerfCallArgBindingV1], c: [PerfCallbackBindingV1]) -> text:
    render_cost_expr_v1(substitute_cost_expr_for_call_v1(e, s, a, c))
expect(render(cm_n("n"), callee, args, [])).to_equal("k")  # oracle: a size named by a formal parameter is replaced by the actual
expect(render(cm_n("N"), canon, args, [])).to_equal("k")  # oracle: a size named by the parameter's canonical variable is replaced too
expect(render(cm_n("z"), callee, args, [])).to_equal("z.length")  # oracle: an unbound size is left as it is
expect(render(cm_n("N"), canon, [], [])).to_equal("N")  # oracle: a canonical variable whose parameter has no binding is left as it is
val canon_other = [cm_arg("unrelated", "k")]
expect(render(cm_n("N"), canon, canon_other, [])).to_equal("N")  # oracle: a canonical variable whose parameter is bound to nothing here is left alone even when other bindings exist
expect(render(cm_c(4), callee, args, [])).to_equal("4")  # oracle: constants pass through
expect(render(CostExprV1.UnknownTerm("x"), callee, args, [])).to_equal("unknown(x)")  # oracle: unknown terms pass through
step("Substitute through each composite kind")
expect(render(CostExprV1.Add([cm_n("n"), cm_c(1)]), callee, args, [])).to_equal("k + 1")  # oracle: sums substitute termwise
expect(render(CostExprV1.Multiply([cm_n("n"), cm_n("n")]), callee, args, [])).to_equal("k*k")  # oracle: products substitute factorwise
expect(render(CostExprV1.Maximum([cm_n("n"), cm_c(9)]), callee, args, [])).to_equal("max(k, 9)")  # oracle: maxima substitute branchwise
expect(render(CostExprV1.LogBound(cm_n("n")), callee, args, [])).to_equal("log(k)")  # oracle: log substitutes inside
expect(render(CostExprV1.TriangularSum(cm_n("n")), callee, args, [])).to_equal("triangular(k)")  # oracle: a triangular sum substitutes its outer size
expect(render(CostExprV1.AggregateSize(cm_n("n"), cm_c(2)), callee, args, [])).to_equal("k + 2")  # oracle: both aggregate parts substitute
expect(render(CostExprV1.KnownCalleeCost("h", cm_n("n")), callee, args, [])).to_equal("k")  # oracle: a nested callee cost substitutes inside
step("Substitute callbacks by size prefix and by callback term")
val known = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: true, body_cost: cm_n("t"), captured_sizes: [], unknown_reason: "")
val unknown = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: false, body_cost: cm_c(0), captured_sizes: [], unknown_reason: "why")
val bare = PerfCallbackBindingV1(formal_callback_param: "cb", is_known: false, body_cost: cm_c(0), captured_sizes: [], unknown_reason: "")
val other = PerfCallbackBindingV1(formal_callback_param: "other", is_known: true, body_cost: cm_c(7), captured_sizes: [], unknown_reason: "")
val cb_size = cm_n("callback:cb")
expect(render(cb_size, callee, args, [other, known])).to_equal("t.length")  # oracle: the first binding with the right name wins and others are skipped
expect(render(cb_size, callee, args, [unknown])).to_equal("unknown(why)")  # oracle: an unknown callback with a reason carries the reason
expect(render(cb_size, callee, args, [bare])).to_equal("unknown(unknown_callback_cb)")  # oracle: with no reason it is named after the callback
expect(render(cb_size, callee, args, [other])).to_equal("unknown(unbound_callback_cb)")  # oracle: only bindings for other callbacks leave it unbound
val term = CostExprV1.CallbackTerm("cb", cm_n("n"), cm_c(5))
expect(render(term, callee, args, [known])).to_equal("k*t.length")  # oracle: a known callback replaces the term's body with its own cost
expect(render(term, callee, args, [unknown])).to_equal("k*unknown(why)")  # oracle: an unknown callback keeps the invocation count and the reason
expect(render(term, callee, args, [bare])).to_equal("k*unknown(unknown_callback_cb)")  # oracle: with no reason the term is named after the callback
expect(render(term, callee, args, [other])).to_equal("5*k")  # oracle: with no binding for this callback the term keeps its own body
expect(render(term, callee, args, [])).to_equal("5*k")  # oracle: with no bindings at all the term is only re-based on the actual size
```

</details>

### summary lookup and digest

#### finds a resource bound by dimension and digests the semantic surface

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Look up each of the three bounds and one that is absent
   - Expected: find_resource_bound_v1(res.summary, PerfResourceDimension.Work).unwrap().rendered_expression equals `"n")  # oracle: the work bound is found`
   - Expected: find_resource_bound_v1(res.summary, PerfResourceDimension.AllocCount).? is true
   - Expected: find_resource_bound_v1(res.summary, PerfResourceDimension.AllocBytesTotal).? is true
   - Expected: find_resource_bound_v1(res.summary, PerfResourceDimension.IoCalls).? is false
- Digest the summary, then change one field at a time
   - Expected: digest.len() equals `64)  # oracle: a SHA-256 hex digest has 64 characters`
   - Expected: cost_summary_exported_digest_v1(res.summary) equals `digest)  # oracle: the digest is deterministic`
- Check the default configuration
   - Expected: cfg.analyzer_version equals `"perf-analyzer-1.0.0")  # oracle: the analyzer version is part of the default... (full value in folded executable source)`
   - Expected: cfg.model_version equals `"perf-model-v1")  # oracle: the cost model version is part of the default con... (full value in folded executable source)`
   - Expected: cfg.configuration_fingerprint equals `"cfg-default-v1")  # oracle: the configuration fingerprint is fixed for the d... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Look up each of the three bounds and one that is absent")
val res = cm_run(cm_model("f", ["n"], [], cm_scan("n", cm_step(cm_c(1)))))
expect(find_resource_bound_v1(res.summary, PerfResourceDimension.Work).unwrap().rendered_expression).to_equal("n")  # oracle: the work bound is found
expect(find_resource_bound_v1(res.summary, PerfResourceDimension.AllocCount).?).to_equal(true)  # oracle: the allocation count bound is found
expect(find_resource_bound_v1(res.summary, PerfResourceDimension.AllocBytesTotal).?).to_equal(true)  # oracle: the allocated bytes bound is found
expect(find_resource_bound_v1(res.summary, PerfResourceDimension.IoCalls).?).to_equal(false)  # oracle: a dimension the summary does not carry is absent
step("Digest the summary, then change one field at a time")
val digest = cost_summary_exported_digest_v1(res.summary)
expect(digest.len()).to_equal(64)  # oracle: a SHA-256 hex digest has 64 characters
expect(cost_summary_exported_digest_v1(res.summary)).to_equal(digest)  # oracle: the digest is deterministic
var other_effects = res.summary
other_effects.effects_summary_id = "other"
expect(cost_summary_exported_digest_v1(other_effects)).to_not_equal(digest)  # oracle: the effects summary id is part of the surface
var other_params = res.summary
other_params.size_parameters = cm_params(["n", "m"])
expect(cost_summary_exported_digest_v1(other_params)).to_not_equal(digest)  # oracle: size parameters are part of the surface
var other_relations = res.summary
other_relations.size_relations = [SizeRelationV1(lhs_var: "a", relation_op: "==", rhs_var: "b")]
expect(cost_summary_exported_digest_v1(other_relations)).to_not_equal(digest)  # oracle: size relations are part of the surface
var other_callbacks = res.summary
other_callbacks.callback_cost_parameters = ["cb"]
expect(cost_summary_exported_digest_v1(other_callbacks)).to_not_equal(digest)  # oracle: callback cost parameters are part of the surface
var other_unresolved = res.summary
other_unresolved.unresolved_terms = ["x"]
expect(cost_summary_exported_digest_v1(other_unresolved)).to_not_equal(digest)  # oracle: unresolved terms are part of the surface
step("Check the default configuration")
val cfg = default_perf_summarizer_config_v1()
expect(cfg.analyzer_version).to_equal("perf-analyzer-1.0.0")  # oracle: the analyzer version is part of the default configuration
expect(cfg.model_version).to_equal("perf-model-v1")  # oracle: the cost model version is part of the default configuration
expect(cfg.configuration_fingerprint).to_equal("cfg-default-v1")  # oracle: the configuration fingerprint is fixed for the default
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
- `REQ-019`
- `REQ-016`
- `REQ-010`
- `REQ-020`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `82113fc353631cf015ee501e9a828bc3c983f6b5da48c42373f91d4a98c23020`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `82113fc353631cf015ee501e9a828bc3c983f6b5da48c42373f91d4a98c23020`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `82113fc353631cf015ee501e9a828bc3c983f6b5da48c42373f91d4a98c23020`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/perf_cost_summary_model_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_model_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_model_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
