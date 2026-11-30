# perf_caller_propagation_graph_spec

> Executable specification of caller cost propagation in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_caller_propagation_graph_spec

Executable specification of caller cost propagation in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_caller_propagation_graph_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of caller cost propagation in
`src/compiler/35.semantics/perf/caller_propagation_v1.spl`. Function cost
summaries are computed bottom-up over the call graph: each callee is summarized
before its callers, a strongly connected component (mutual or self recursion)
is not bounded and gets an explicit unknown summary with a finding, and an
incremental update recomputes only what an edit can reach. A caller is
recomputed when a callee's exported digest changes and reused when it does not.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint and LSP
code that keep summaries between runs.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_caller_propagation_graph_spec.spl`.
Scenarios build small call graphs of structural models: a leaf `g`, a middle
function `f` calling `g`, and a top function `t` calling `f`. The evaluation
order, recomputed set, reused set and invalidated callers are the observable
results.

## Compatibility and limitations
Recursion is reported, not solved: every member of a recursive component gets
an unknown work bound named `recursive_scc`. A callee outside the supplied model
set is ignored by the graph and is reported as unresolved by the summarizer.

## Verification guidance and troubleshooting
A callee that appears after its caller in the evaluation order means the
component ordering broke. A caller in `reused` after a callee's bound changed
means the exported digest no longer covers the changed field.

## Scenarios

### direct callee collection

<details>
<summary>Advanced: collects callees through sequences, branches and loops, once each, in source order</summary>

#### collects callees through sequences, branches and loops, once each, in source order

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect from a sequence holding a branch and a loop
   - Expected: collect_direct_callees_v1(body) equals `["a", "b", "c", "d"])  # oracle: then-side before else-side, loop bodies incl... (full value in folded executable source)`
   - Expected: collect_direct_callees_v1(gp_step(CostExprV1.Const(1))) equals `[])  # oracle: a body with no call has no callees`
   - Expected: collect_direct_callees_v1(gp_call("solo")) equals `["solo"])  # oracle: a single call is collected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Collect from a sequence holding a branch and a loop")
val body = gp_seq([
    gp_call("a"),
    PerfBodyNodeV1.Branch(CostExprV1.Const(1), gp_call("b"), gp_call("c"), gp_span(3)),
    PerfBodyNodeV1.LoopRegion(PerfLoopShapeV1.LinearScan(gp_n("n")), gp_call("d"), gp_span(3)),
    gp_call("a"),
    gp_call(""),
    gp_step(CostExprV1.Const(1)),
    PerfBodyNodeV1.UnknownRegion("opaque", gp_span(3))
])
expect(collect_direct_callees_v1(body)).to_equal(["a", "b", "c", "d"])  # oracle: then-side before else-side, loop bodies included, the repeated callee once and the blank callee never
expect(collect_direct_callees_v1(gp_step(CostExprV1.Const(1)))).to_equal([])  # oracle: a body with no call has no callees
expect(collect_direct_callees_v1(gp_call("solo"))).to_equal(["solo"])  # oracle: a single call is collected
```

</details>


</details>

#### substitutes callee bounds through the same rule as the summarizer

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Substitute an actual size into a callee expression


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Substitute an actual size into a callee expression")
val callee = propagate_call_graph_v1([gp_model("g", gp_step(gp_n("n")))], default_perf_summarizer_config_v1()).summaries["g"]
val bound = PerfCallArgBindingV1(formal_param: "n", actual_size: gp_n("k"))
val substituted = substitute_callee_cost_expr_v1(gp_n("n"), callee, [bound], [])
match substituted:
    case CostExprV1.Size(name, _): expect(name).to_equal("k")  # oracle: the formal n is replaced by the actual k
    case _: expect("not a size").to_equal("a size")  # oracle: a size substitutes to a size
```

</details>

### recursive component detection

#### reports self recursion, mutual recursion and larger cycles, and ignores acyclic edges

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Detect each recursive shape
   - Expected: gp_sccs([gp_model("a", gp_call("a"))]) equals `"a")  # oracle: a function that calls itself is its own recursive component`
   - Expected: gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_call("a"))]) equals `"b+a")  # oracle: two functions that call each other form one component, list... (full value in folded executable source)`
   - Expected: gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_call("c")), gp_model("c", gp_call("a"))]) equals `"c+b+a")  # oracle: a three-function cycle is one component`
   - Expected: gp_sccs(gp_chain(CostExprV1.Const(1))) equals `"")  # oracle: a chain without a back edge has no recursive component`
   - Expected: gp_sccs([gp_model("a", gp_call("outside"))]) equals `"")  # oracle: a call to a function outside the model set creates no edge`
   - Expected: gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_step(CostExprV1.Const(1))), gp_model("c", gp_call("c"))]) equals `"c")  # oracle: only the self-recursive function is reported among unrelated ... (full value in folded executable source)`
- Detect two separate cycles and cross edges that must not join components
   - Expected: gp_sccs(two) equals `"b+a ; y+x")  # oracle: separate cycles stay separate and appear in model order`
   - Expected: gp_sccs(cross) equals `"")  # oracle: an edge to an already finished component is not a cycle`
   - Expected: gp_sccs(back_edges) equals `"c+b+a")  # oracle: two back edges from the last function still make one comp... (full value in folded executable source)`
   - Expected: gp_sccs(reentered) equals `"c+b+a")  # oracle: a function reached from two different callers inside a cy... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Detect each recursive shape")
expect(gp_sccs([gp_model("a", gp_call("a"))])).to_equal("a")  # oracle: a function that calls itself is its own recursive component
expect(gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_call("a"))])).to_equal("b+a")  # oracle: two functions that call each other form one component, listed in reverse discovery order
expect(gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_call("c")), gp_model("c", gp_call("a"))])).to_equal("c+b+a")  # oracle: a three-function cycle is one component
expect(gp_sccs(gp_chain(CostExprV1.Const(1)))).to_equal("")  # oracle: a chain without a back edge has no recursive component
expect(gp_sccs([gp_model("a", gp_call("outside"))])).to_equal("")  # oracle: a call to a function outside the model set creates no edge
expect(gp_sccs([gp_model("a", gp_call("b")), gp_model("b", gp_step(CostExprV1.Const(1))), gp_model("c", gp_call("c"))])).to_equal("c")  # oracle: only the self-recursive function is reported among unrelated functions
step("Detect two separate cycles and cross edges that must not join components")
val two = [gp_model("a", gp_call("b")), gp_model("b", gp_call("a")), gp_model("x", gp_call("y")), gp_model("y", gp_call("x"))]
expect(gp_sccs(two)).to_equal("b+a ; y+x")  # oracle: separate cycles stay separate and appear in model order
val cross = [
    gp_model("a", gp_seq([gp_call("b"), gp_call("c")])),
    gp_model("b", gp_call("c")),
    gp_model("c", gp_step(CostExprV1.Const(1)))
]
expect(gp_sccs(cross)).to_equal("")  # oracle: an edge to an already finished component is not a cycle
val back_edges = [
    gp_model("a", gp_call("b")),
    gp_model("b", gp_call("c")),
    gp_model("c", gp_seq([gp_call("a"), gp_call("b")]))
]
expect(gp_sccs(back_edges)).to_equal("c+b+a")  # oracle: two back edges from the last function still make one component
val reentered = [
    gp_model("a", gp_seq([gp_call("b"), gp_call("c")])),
    gp_model("b", gp_call("a")),
    gp_model("c", gp_call("b"))
]
expect(gp_sccs(reentered)).to_equal("c+b+a")  # oracle: a function reached from two different callers inside a cycle joins that one component
```

</details>

### bottom-up propagation

#### summarizes callees before callers and substitutes their bounds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Propagate a three-function chain
   - Expected: res.evaluation_order equals `["g", "f", "t"])  # oracle: the leaf comes first and the top function last`
   - Expected: gp_work(res, "g") equals `"n")  # oracle: the leaf's own bound`
   - Expected: gp_work(res, "f") equals `"n")  # oracle: the middle function inherits the leaf's bound`
   - Expected: gp_work(res, "t") equals `"n")  # oracle: the top function inherits it through the middle one`
   - Expected: res.recursive_sccs equals `[])  # oracle: the chain has no recursion`
   - Expected: res.findings.len() equals `0)  # oracle: nothing is unresolved`
   - Expected: res.exported_digests["f"] equals `res.summaries["f"].implementation_digest)  # oracle: the exported digest is t... (full value in folded executable source)`
   - Expected: res.summaries["t"].dependency_summary_hashes equals `[res.exported_digests["f"]])  # oracle: a caller depends on the digest of the... (full value in folded executable source)`
- Propagate a graph with an unresolved callee
   - Expected: dangling.findings.len() equals `1)  # oracle: the summarizer reports the unresolved call`
   - Expected: dangling.findings[0].rule_code equals `"PERF-ANALYSIS-001")  # oracle: as an analysis coverage finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Propagate a three-function chain")
val res = propagate_call_graph_v1(gp_chain(gp_n("n")), default_perf_summarizer_config_v1())
expect(res.evaluation_order).to_equal(["g", "f", "t"])  # oracle: the leaf comes first and the top function last
expect(gp_work(res, "g")).to_equal("n")  # oracle: the leaf's own bound
expect(gp_work(res, "f")).to_equal("n")  # oracle: the middle function inherits the leaf's bound
expect(gp_work(res, "t")).to_equal("n")  # oracle: the top function inherits it through the middle one
expect(res.recursive_sccs).to_equal([])  # oracle: the chain has no recursion
expect(res.findings.len()).to_equal(0)  # oracle: nothing is unresolved
expect(res.exported_digests["f"]).to_equal(res.summaries["f"].implementation_digest)  # oracle: the exported digest is the summary's implementation digest
expect(res.summaries["t"].dependency_summary_hashes).to_equal([res.exported_digests["f"]])  # oracle: a caller depends on the digest of the callee it was built from
step("Propagate a graph with an unresolved callee")
val dangling = propagate_call_graph_v1([gp_model("a", gp_call("outside"))], default_perf_summarizer_config_v1())
expect(dangling.findings.len()).to_equal(1)  # oracle: the summarizer reports the unresolved call
expect(dangling.findings[0].rule_code).to_equal("PERF-ANALYSIS-001")  # oracle: as an analysis coverage finding
```

</details>

#### gives every member of a recursive component an explicit unknown bound and a finding

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Propagate a mutual recursion with a caller outside it
   - Expected: res.recursive_sccs equals `[["b", "a"]])  # oracle: one recursive component`
   - Expected: res.evaluation_order equals `["b", "a", "top"])  # oracle: the component is evaluated before the caller ou... (full value in folded executable source)`
   - Expected: gp_work(res, "a") equals `"unknown(recursive_scc)")  # oracle: recursion has no bound in this version`
   - Expected: res.summaries["a"].resource_bounds[0].status equals `AnalysisResultStatus.Unknown)  # oracle: and an unknown status`
   - Expected: res.summaries["a"].provenance_nodes[0].summary_line equals `"recursive cycle [b -> a]")  # oracle: provenance lists the cycle`
   - Expected: res.summaries["a"].unresolved_terms equals `["recursive_scc"])  # oracle: the unresolved term is named`
   - Expected: res.findings[0].message equals `"Unsupported recursive strongly connected component [b, a]; reporting explici... (full value in folded executable source)`
   - Expected: res.findings[0].stable_occurrence_id equals `"b:PERF-ANALYSIS-001:recursive_scc")  # oracle: occurrence ids are per member`
   - Expected: res.exported_digests["a"] equals `res.summaries["a"].implementation_digest)  # oracle: the digest is computed f... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Propagate a mutual recursion with a caller outside it")
val models = [gp_model("top", gp_call("a")), gp_model("a", gp_call("b")), gp_model("b", gp_call("a"))]
val res = propagate_call_graph_v1(models, default_perf_summarizer_config_v1())
expect(res.recursive_sccs).to_equal([["b", "a"]])  # oracle: one recursive component
expect(res.evaluation_order).to_equal(["b", "a", "top"])  # oracle: the component is evaluated before the caller outside it
expect(gp_work(res, "a")).to_equal("unknown(recursive_scc)")  # oracle: recursion has no bound in this version
expect(res.summaries["a"].resource_bounds[0].status).to_equal(AnalysisResultStatus.Unknown)  # oracle: and an unknown status
expect(res.summaries["a"].provenance_nodes[0].summary_line).to_equal("recursive cycle [b -> a]")  # oracle: provenance lists the cycle
expect(res.summaries["a"].unresolved_terms).to_equal(["recursive_scc"])  # oracle: the unresolved term is named
expect(res.findings.len()).to_be_greater_than(2)  # oracle: each member and the caller report their own finding
expect(res.findings[0].message).to_equal("Unsupported recursive strongly connected component [b, a]; reporting explicit unknown bound")  # oracle: the finding names the component
expect(res.findings[0].stable_occurrence_id).to_equal("b:PERF-ANALYSIS-001:recursive_scc")  # oracle: occurrence ids are per member
expect(res.exported_digests["a"]).to_equal(res.summaries["a"].implementation_digest)  # oracle: the digest is computed for the unknown summary too
```

</details>

### incremental update

#### recomputes an edited function and its callers when the exported bound changes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Edit the leaf so that its bound changes
   - Expected: after.recomputed_ids equals `["g", "f", "t"])  # oracle: the edit and both transitive callers are recomput... (full value in folded executable source)`
   - Expected: after.reused_ids equals `[])  # oracle: nothing can be reused`
   - Expected: after.invalidated_caller_ids equals `["f", "t"])  # oracle: both callers were invalidated by the changed digest, t... (full value in folded executable source)`
   - Expected: gp_work(after.snapshot, "t") equals `"n")  # oracle: the new bound reached the top function`
   - Expected: after.snapshot.evaluation_order equals `["g", "f", "t"])  # oracle: the order is the same bottom-up order`
- Edit the leaf without changing anything its callers can see
   - Expected: same.recomputed_ids equals `["g"])  # oracle: only the edited function is recomputed`
   - Expected: same.reused_ids equals `["f", "t"])  # oracle: its callers keep their previous summaries`
   - Expected: same.invalidated_caller_ids equals `[])  # oracle: the digest did not change, so no caller is invalidated`
- Edit the leaf and its direct caller together
   - Expected: both.invalidated_caller_ids equals `["t"])  # oracle: a caller that was edited itself is not counted as invalidat... (full value in folded executable source)`
- Change two callees of one caller, and edit a caller of a recursive member
   - Expected: fan_after.invalidated_caller_ids equals `["f"])  # oracle: a caller invalidated by two callees is listed once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Edit the leaf so that its bound changes")
val config = default_perf_summarizer_config_v1()
val before = propagate_call_graph_v1(gp_chain(CostExprV1.Const(1)), config)
val after = propagate_incremental_update_v1(before, gp_chain(gp_n("n")), ["g"], config)
expect(after.recomputed_ids).to_equal(["g", "f", "t"])  # oracle: the edit and both transitive callers are recomputed in evaluation order
expect(after.reused_ids).to_equal([])  # oracle: nothing can be reused
expect(after.invalidated_caller_ids).to_equal(["f", "t"])  # oracle: both callers were invalidated by the changed digest, the edited function is not its own caller
expect(gp_work(after.snapshot, "t")).to_equal("n")  # oracle: the new bound reached the top function
expect(after.snapshot.evaluation_order).to_equal(["g", "f", "t"])  # oracle: the order is the same bottom-up order
step("Edit the leaf without changing anything its callers can see")
val same = propagate_incremental_update_v1(before, gp_chain(CostExprV1.Const(1)), ["g"], config)
expect(same.recomputed_ids).to_equal(["g"])  # oracle: only the edited function is recomputed
expect(same.reused_ids).to_equal(["f", "t"])  # oracle: its callers keep their previous summaries
expect(same.invalidated_caller_ids).to_equal([])  # oracle: the digest did not change, so no caller is invalidated
step("Edit the leaf and its direct caller together")
val both = propagate_incremental_update_v1(before, gp_chain(gp_n("n")), ["g", "f"], config)
expect(both.invalidated_caller_ids).to_equal(["t"])  # oracle: a caller that was edited itself is not counted as invalidated by the callee
step("Change two callees of one caller, and edit a caller of a recursive member")
val fan_models = fn(g_cost: CostExprV1, h_cost: CostExprV1) -> [PerfFunctionModelV1]:
    [gp_model("f", gp_seq([gp_call("g"), gp_call("h")])), gp_model("g", gp_step(g_cost)), gp_model("h", gp_step(h_cost))]
val fan_before = propagate_call_graph_v1(fan_models(CostExprV1.Const(1), CostExprV1.Const(1)), config)
val fan_after = propagate_incremental_update_v1(fan_before, fan_models(gp_n("n"), gp_n("m")), ["g", "h"], config)
expect(fan_after.invalidated_caller_ids).to_equal(["f"])  # oracle: a caller invalidated by two callees is listed once
```

</details>

#### recomputes functions that are new and reuses previous findings of unchanged ones

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Add a function the previous snapshot has never seen
   - Expected: grown.recomputed_ids equals `["c"])  # oracle: only the new function is computed`
   - Expected: grown.reused_ids.len() equals `2)  # oracle: the two known functions are reused`
   - Expected: grown.snapshot.findings.len() equals `1)  # oracle: the previous finding of the unchanged unresolved caller is carr... (full value in folded executable source)`
   - Expected: grown.snapshot.findings[0].function_id equals `"a")  # oracle: it is the finding of function a`
- Call a function outside the model set from an edited function
   - Expected: edited.recomputed_ids equals `["b"])  # oracle: b changed and a did not`
- List the same function twice, so that its caller is registered twice
   - Expected: twice.reused_ids contains `b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Add a function the previous snapshot has never seen")
val config = default_perf_summarizer_config_v1()
val before = propagate_call_graph_v1([gp_model("a", gp_call("outside")), gp_model("b", gp_step(CostExprV1.Const(1)))], config)
val grown = propagate_incremental_update_v1(before, [gp_model("a", gp_call("outside")), gp_model("b", gp_step(CostExprV1.Const(1))), gp_model("c", gp_step(CostExprV1.Const(2)))], [], config)
expect(grown.recomputed_ids).to_equal(["c"])  # oracle: only the new function is computed
expect(grown.reused_ids.len()).to_equal(2)  # oracle: the two known functions are reused
expect(grown.snapshot.findings.len()).to_equal(1)  # oracle: the previous finding of the unchanged unresolved caller is carried over
expect(grown.snapshot.findings[0].function_id).to_equal("a")  # oracle: it is the finding of function a
step("Call a function outside the model set from an edited function")
val edited = propagate_incremental_update_v1(before, [gp_model("a", gp_call("outside")), gp_model("b", gp_call("a"))], ["b"], config)
expect(edited.recomputed_ids).to_equal(["b"])  # oracle: b changed and a did not
step("List the same function twice, so that its caller is registered twice")
val twice = propagate_incremental_update_v1(before, [gp_model("b", gp_step(CostExprV1.Const(1))), gp_model("a", gp_call("b")), gp_model("a", gp_call("b"))], [], config)
expect(twice.reused_ids.contains("b")).to_equal(true)  # oracle: a duplicate model entry does not disturb the callee
```

</details>

#### treats a recursive component as one unit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Update a graph with a recursive pair, editing one member
   - Expected: edited.recomputed_ids equals `["b", "a"])  # oracle: editing one member recomputes both members`
   - Expected: edited.invalidated_caller_ids equals `[])  # oracle: the unknown summary did not change, so the outside caller is n... (full value in folded executable source)`
   - Expected: edited.reused_ids equals `["c"])  # oracle: the caller outside the component is reused`
- Update the same graph with no edit
   - Expected: untouched.recomputed_ids equals `[])  # oracle: with no edit nothing is recomputed`
   - Expected: untouched.reused_ids.len() equals `3)  # oracle: everything is reused, the recursive members included`
   - Expected: untouched.snapshot.findings.len() equals `before.findings.len())  # oracle: the recursive findings are carried over`
- Introduce the recursive pair in a snapshot that never had it
   - Expected: fresh.invalidated_caller_ids equals `["a", "c", "b"])  # oracle: members are processed b then a; b invalidates its... (full value in folded executable source)`
   - Expected: fresh_edited.invalidated_caller_ids equals `["a", "b"])  # oracle: the edited caller c is never reported as invalidated, ... (full value in folded executable source)`
- Reuse one member of a recursive pair after a previous run that knew only that member
   - Expected: from_nothing.reused_ids equals `[])  # oracle: with an empty previous snapshot nothing is reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Update a graph with a recursive pair, editing one member")
val config = default_perf_summarizer_config_v1()
val models = [gp_model("a", gp_call("b")), gp_model("b", gp_call("a")), gp_model("c", gp_seq([gp_call("a"), gp_call("b")]))]
val before = propagate_call_graph_v1(models, config)
val edited = propagate_incremental_update_v1(before, models, ["a"], config)
expect(edited.recomputed_ids).to_equal(["b", "a"])  # oracle: editing one member recomputes both members
expect(edited.invalidated_caller_ids).to_equal([])  # oracle: the unknown summary did not change, so the outside caller is not invalidated
expect(edited.reused_ids).to_equal(["c"])  # oracle: the caller outside the component is reused
step("Update the same graph with no edit")
val untouched = propagate_incremental_update_v1(before, models, [], config)
expect(untouched.recomputed_ids).to_equal([])  # oracle: with no edit nothing is recomputed
expect(untouched.reused_ids.len()).to_equal(3)  # oracle: everything is reused, the recursive members included
expect(untouched.snapshot.findings.len()).to_equal(before.findings.len())  # oracle: the recursive findings are carried over
step("Introduce the recursive pair in a snapshot that never had it")
val fresh = propagate_incremental_update_v1(propagate_call_graph_v1([gp_model("c", gp_step(CostExprV1.Const(1)))], config), models, [], config)
expect(fresh.recomputed_ids.len()).to_be_greater_than(1)  # oracle: members with no previous summary are always recomputed
expect(fresh.invalidated_caller_ids).to_equal(["a", "c", "b"])  # oracle: members are processed b then a; b invalidates its callers a and c, a then invalidates b and finds c already listed
val fresh_edited = propagate_incremental_update_v1(propagate_call_graph_v1([gp_model("c", gp_step(CostExprV1.Const(1)))], config), models, ["c"], config)
expect(fresh_edited.invalidated_caller_ids).to_equal(["a", "b"])  # oracle: the edited caller c is never reported as invalidated, and a and b invalidate each other
step("Reuse one member of a recursive pair after a previous run that knew only that member")
val partial_prev = CallGraphPropagationResultV1(summaries: {}, exported_digests: {}, findings: [], recursive_sccs: [], evaluation_order: [])
val from_nothing = propagate_incremental_update_v1(partial_prev, models, [], config)
expect(from_nothing.reused_ids).to_equal([])  # oracle: with an empty previous snapshot nothing is reused
```

</details>

#### carries every previous finding of a reused function, and none when the previous snapshot kept none

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reuse a function whose previous snapshot holds two findings for it
   - Expected: a_findings equals `2)  # oracle: both previous findings of the reused function a are carried ove... (full value in folded executable source)`
- Reuse a recursive pair whose previous snapshot kept no findings
   - Expected: quiet.reused_ids.len() equals `3)  # oracle: all three functions are reused from the summaries`
   - Expected: quiet.snapshot.findings.len() equals `0)  # oracle: with no previous findings none are invented for the recursive m... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Reuse a function whose previous snapshot holds two findings for it")
val config = default_perf_summarizer_config_v1()
val models = [gp_model("a", gp_call("outside")), gp_model("b", gp_call("c")), gp_model("c", gp_call("b"))]
val before = propagate_call_graph_v1(models, config)
var doubled = before
doubled.findings = before.findings + before.findings
val again = propagate_incremental_update_v1(doubled, models, [], config)
var a_findings = 0
for f in again.snapshot.findings:
    if f.function_id == "a":
        a_findings = a_findings + 1
expect(a_findings).to_equal(2)  # oracle: both previous findings of the reused function a are carried over, not just the first
step("Reuse a recursive pair whose previous snapshot kept no findings")
var stripped = before
stripped.findings = []
val quiet = propagate_incremental_update_v1(stripped, models, [], config)
expect(quiet.reused_ids.len()).to_equal(3)  # oracle: all three functions are reused from the summaries
expect(quiet.snapshot.findings.len()).to_equal(0)  # oracle: with no previous findings none are invented for the recursive members
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-019`
- `REQ-020`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `13c4c4cc3028cc15478505a3a01c097a5328cbf1108eea126332acad75722d67`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `13c4c4cc3028cc15478505a3a01c097a5328cbf1108eea126332acad75722d67`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `13c4c4cc3028cc15478505a3a01c097a5328cbf1108eea126332acad75722d67`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_caller_propagation_graph_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_caller_propagation_graph_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_caller_propagation_graph_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_caller_propagation_graph_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
