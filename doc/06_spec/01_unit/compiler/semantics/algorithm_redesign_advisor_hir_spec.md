# algorithm_redesign_advisor_hir_spec

> Executable specification of the typed-HIR detectors of the algorithm redesign

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# algorithm_redesign_advisor_hir_spec

Executable specification of the typed-HIR detectors of the algorithm redesign

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/algorithm_redesign_advisor_hir_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the typed-HIR detectors of the algorithm redesign
advisor in `src/compiler/35.semantics/perf/algorithm_redesign_advisor_v1.spl`.
Three detectors read a `HirFunction` and report superlinear patterns that
persist in functional collection syntax: a loop that copies its growing
accumulator, a lazy view enumerated more than once, and a nested key-matching
scan written either as nested loops or as `outer.map(o -> inner.filter(...))`.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint pipeline
that runs the detectors under `--profile=perf`.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/algorithm_redesign_advisor_hir_spec.spl`.
Scenarios build `HirFunction` values by hand. Every detector scenario has one
positive fixture and then varies exactly one aspect of it, so a failure names
the guard that stopped holding. The descriptor-level advisors are specified in
`algorithm_redesign_advisor_descriptors_spec.spl`.

## Compatibility and limitations
Method identity comes from the collection registry when the call resolved to a
symbol, and from the spelling only when it did not resolve at all. A call that
resolved to a symbol the registry does not know is never treated as a map,
filter or lazy view by the lazy-view detector. Loop variable names are only
known for function parameters; other variables are named `outer` and `inner`.

## Verification guidance and troubleshooting
A missing finding usually means the shape guard rejected the fixture: the key
comparison must be an equality between the two loop variables, the inner source
must differ from the outer source, and lambdas must take exactly one parameter.

## Scenarios

### HIR detector: growing accumulator copy

<details>
<summary>Advanced: reports a loop that rebuilds its accumulator from itself on every iteration</summary>

#### reports a loop that rebuilds its accumulator from itself on every iteration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Detect `acc = acc ++ [item]` over an array, `acc = acc + item` over text, and `acc += item`
   - Expected: array_hits.len() equals `1)  # oracle: one loop copies its accumulator once per element`
   - Expected: array_hits[0].work_bound.assumptions[0] equals `"Each step copies the growing Array accumulator 'acc'")  # oracle: the contai... (full value in folded executable source)`
   - Expected: array_hits[0].finding.rule_code equals `"PERF-ALLOC-001")  # oracle: the allocation rule owns the finding`
   - Expected: array_hits[0].candidate.expected_old_text equals `"acc = acc ++ [item]")  # oracle: the text to replace is the accumulator copy`
   - Expected: text_hits[0].work_bound.assumptions[0] equals `"Each step copies the growing Text accumulator 'acc'")  # oracle: a text accu... (full value in folded executable source)`
   - Expected: compound.len() equals `1)  # oracle: a compound assignment on an immutable-value accumulator also re... (full value in folded executable source)`
- Name the input from a parameter by its symbol, from an unknown symbol, and from an expression that is not a variable


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Detect `acc = acc ++ [item]` over an array, `acc = acc + item` over text, and `acc += item`")
val acc = hv_named(15, "acc")
val item = hv_named(16, "item")
val items = hv_named(14, "items")
val params = [hv_param(14, "items")]
val concat = hv_binary(HirBinOp.Concat, acc, hv_expr(HirExprKind.ArrayLit([item], None)))
val array_hits = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_expr(HirExprKind.ArrayLit([], None))), hv_stmt(hv_for(16, items, hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(array_hits.len()).to_equal(1)  # oracle: one loop copies its accumulator once per element
expect(array_hits[0].work_bound.assumptions[0]).to_equal("Each step copies the growing Array accumulator 'acc'")  # oracle: the container kind comes from the let's declared type
expect(array_hits[0].finding.message).to_start_with("Loop copies growing accumulator 'acc'")  # oracle: a loop is labelled a loop, not a fold
expect(array_hits[0].finding.rule_code).to_equal("PERF-ALLOC-001")  # oracle: the allocation rule owns the finding
expect(array_hits[0].candidate.expected_old_text).to_equal("acc = acc ++ [item]")  # oracle: the text to replace is the accumulator copy
val text_add = hv_binary(HirBinOp.Add, acc, item)
val text_t = hv_type(HirTypeKind.Str)
val text_hits = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, text_t, hv_unit()), hv_stmt(hv_for(16, items, hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, text_add), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(text_hits[0].work_bound.assumptions[0]).to_equal("Each step copies the growing Text accumulator 'acc'")  # oracle: a text accumulator is reported as Text
val compound = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([HirStmt(kind: HirStmtKind.Assign(acc, Some(HirAssignOp.Add), item), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(compound.len()).to_equal(1)  # oracle: a compound assignment on an immutable-value accumulator also rebuilds it
step("Name the input from a parameter by its symbol, from an unknown symbol, and from an expression that is not a variable")
val by_param = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, hv_var(14), hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(by_param[0].work_bound.rendered_expression).to_contain("length(items)")  # oracle: a bare variable that is a parameter is named by the parameter
val unknown_var = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, hv_var(77), hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(unknown_var[0].work_bound.rendered_expression).to_contain("length(v77)")  # oracle: a variable with no known name is rendered by its symbol id
val no_var = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, hv_expr(HirExprKind.IntLit(3, None)), hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(no_var[0].work_bound.rendered_expression).to_contain("length(items)")  # oracle: an iterator that is not a variable falls back to the generic name items
val blank_target = detect_hir_growing_accumulators_v1(hv_fn(params, hv_block([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([HirStmt(kind: HirStmtKind.Assign(hv_named(15, ""), None, hv_binary(HirBinOp.Concat, hv_named(15, ""), item)), span: hv_span(3))])))]), ""), "rev-1", "dep-1", "src/acc.spl")
expect(blank_target[0].finding.message).to_contain("accumulator 'acc'")  # oracle: an accumulator with an empty name is called acc
```

</details>


</details>

<details>
<summary>Advanced: ignores loops that are not an accumulator copy</summary>

#### ignores loops that are not an accumulator copy

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Vary one aspect of the positive fixture at a time
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign])))]) equals `1)  # oracle: the positive fixture is detected`
   - Expected: count([hv_let(15, hv_i64(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign])))]) equals `0)  # oracle: an integer accumulator has nothing to copy`
   - Expected: count([hv_let(15, hv_arr(), hv_unit())]) equals `0)  # oracle: a let with no following statement has no loop`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_let(17, hv_arr(), hv_unit())]) equals `0)  # oracle: the statement after the let must be an expression statement`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_expr(HirExprKind.IntLit(1, None)))]) equals `0)  # oracle: the expression statement must be a for loop`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign, assign])))]) equals `0)  # oracle: only a single-statement body is matched`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([hv_stmt(concat)])))]) equals `0)  # oracle: the body statement must be an assignment`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([other_target])))]) equals `0)  # oracle: the assignment must update the declared accumulator`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([minus])))]) equals `0)  # oracle: only concatenation and addition copy`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([foreign_lhs])))]) equals `0)  # oracle: the accumulator must be the left operand, otherwise it is prepe... (full value in folded executable source)`
   - Expected: count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([plain_rhs])))]) equals `0)  # oracle: a plain replacement is not a copy of the accumulator`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Vary one aspect of the positive fixture at a time")
val acc = hv_named(15, "acc")
val item = hv_named(16, "item")
val items = hv_named(14, "items")
val params = [hv_param(14, "items")]
val concat = hv_binary(HirBinOp.Concat, acc, item)
val assign = HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))
val count = fn(stmts: [HirStmt]) -> i64:
    detect_hir_growing_accumulators_v1(hv_fn(params, hv_block(stmts), ""), "rev-1", "dep-1", "src/acc.spl").len()
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign])))])).to_equal(1)  # oracle: the positive fixture is detected
expect(count([hv_let(15, hv_i64(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign])))])).to_equal(0)  # oracle: an integer accumulator has nothing to copy
expect(count([hv_let(15, hv_arr(), hv_unit())])).to_equal(0)  # oracle: a let with no following statement has no loop
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_let(17, hv_arr(), hv_unit())])).to_equal(0)  # oracle: the statement after the let must be an expression statement
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_expr(HirExprKind.IntLit(1, None)))])).to_equal(0)  # oracle: the expression statement must be a for loop
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([assign, assign])))])).to_equal(0)  # oracle: only a single-statement body is matched
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([hv_stmt(concat)])))])).to_equal(0)  # oracle: the body statement must be an assignment
val other_target = HirStmt(kind: HirStmtKind.Assign(hv_named(18, "other"), None, concat), span: hv_span(3))
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([other_target])))])).to_equal(0)  # oracle: the assignment must update the declared accumulator
val minus = HirStmt(kind: HirStmtKind.Assign(acc, None, hv_binary(HirBinOp.Sub, acc, item)), span: hv_span(3))
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([minus])))])).to_equal(0)  # oracle: only concatenation and addition copy
val foreign_lhs = HirStmt(kind: HirStmtKind.Assign(acc, None, hv_binary(HirBinOp.Concat, item, acc)), span: hv_span(3))
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([foreign_lhs])))])).to_equal(0)  # oracle: the accumulator must be the left operand, otherwise it is prepended and not copied by this rule
val plain_rhs = HirStmt(kind: HirStmtKind.Assign(acc, None, item), span: hv_span(3))
expect(count([hv_let(15, hv_arr(), hv_unit()), hv_stmt(hv_for(16, items, hv_block([plain_rhs])))])).to_equal(0)  # oracle: a plain replacement is not a copy of the accumulator
```

</details>


</details>

### HIR detector: repeated lazy view

<details>
<summary>Advanced: reports a lazy view that is enumerated twice or inside a loop</summary>

#### reports a lazy view that is enumerated twice or inside a loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind a view with iter() and enumerate it twice through collect()
   - Expected: twice.len() equals `1)  # oracle: two enumerations of one lazy view recompute its pipeline`
   - Expected: twice[0].recomputed_work_bound.rendered_expression equals `"2 * length(items)")  # oracle: two passes over the source parameter`
   - Expected: twice[0].findings[0].stable_occurrence_id equals `"PERF-COST-001:lazy_view:subject:lazy_view")  # oracle: the view is named by ... (full value in folded executable source)`
   - Expected: twice[0].candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: materializing once is a revie... (full value in folded executable source)`
- Enumerate it once only, then once inside a loop
   - Expected: run([hv_let(22, hv_arr(), view_init), pass_a], "").len() equals `0)  # oracle: one enumeration computes the pipeline once`
   - Expected: looped.len() equals `1)  # oracle: one enumeration per loop iteration repeats the pipeline`
   - Expected: looped[0].recomputed_work_bound.rendered_expression equals `"1 * length(outer_loop) * length(items)")  # oracle: the loop bound is named ... (full value in folded executable source)`
- Enumerate it through a nested receiver chain, inside an argument call, in a loop header, and in a later let
   - Expected: nested.len() equals `1)  # oracle: a use buried in a receiver chain and a use inside an argument c... (full value in folded executable source)`
   - Expected: header.len() equals `1)  # oracle: iterating the view in a loop header is an enumeration`
   - Expected: later_let.len() equals `1)  # oracle: a later let that enumerates the view counts like an expression ... (full value in folded executable source)`
   - Expected: later_unnamed[0].findings[0].stable_occurrence_id equals `"PERF-COST-001:lazy_view:subject:view_22")  # oracle: lets that use the view ... (full value in folded executable source)`
   - Expected: bare_arg.len() equals `1)  # oracle: a view passed bare as an argument is enumerated by the callee, ... (full value in folded executable source)`
   - Expected: bare_arg_only.len() equals `0)  # oracle: one bare use and an unrelated argument is a single enumeration`
   - Expected: bare_unnamed[0].findings[0].stable_occurrence_id equals `"PERF-COST-001:lazy_view:subject:lazy_view")  # oracle: an unnamed bare use d... (full value in folded executable source)`
   - Expected: twice_in_loops[0].recomputed_work_bound.rendered_expression equals `"2 * length(outer_loop) * length(items)")  # oracle: two loop-enumerations ar... (full value in folded executable source)`
   - Expected: unnamed_source[0].recomputed_work_bound.rendered_expression equals `"2 * length(items)")  # oracle: when the view source is not a plain variable ... (full value in folded executable source)`
   - Expected: unnamed_source[0].candidate.expected_old_text equals `"val lazy_view = items.iter()")  # oracle: the old text uses the same fallbac... (full value in folded executable source)`
- Enumerate it through an unnamed variable reference, and mix in a different variable
   - Expected: unnamed[0].findings[0].stable_occurrence_id equals `"PERF-COST-001:lazy_view:subject:view_22")  # oracle: a use with no name leav... (full value in folded executable source)`
   - Expected: run([hv_let(22, hv_arr(), view_init), other_use, other_named, pass_a], "").len() equals `0)  # oracle: enumerations of other variables are not enumerations of this view`
   - Expected: run([hv_let(22, hv_arr(), view_init), assigned, pass_a], "").len() equals `0)  # oracle: an assignment statement is not scanned for enumerations`
- Scan a view that is enumerated inside a loop body by a non-expression statement
   - Expected: run([hv_let(22, hv_arr(), view_init), hv_stmt(loop_with_let)], "").len() equals `0)  # oracle: only expression statements inside a loop body are scanned`


<details>
<summary>Executable SSpec</summary>

Runnable source: 53 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Bind a view with iter() and enumerate it twice through collect()")
val reg = hv_registry()
val items = hv_named(14, "items")
val params = [hv_param(14, "items")]
val view_init = hv_call(items, "iter", [], hv_res(H_ITER))
val view_a = hv_named(22, "lazy_view")
val pass_a = hv_stmt(hv_call(view_a, "collect", [], hv_res(H_COLLECT)))
val run = fn(stmts: [HirStmt], region: text) -> [RepeatedLazyViewAdviceV1]:
    detect_hir_repeated_lazy_views_v1(hv_fn(params, hv_block(stmts), region), "rev-1", "dep-1", "src/views.spl", reg)
val twice = run([hv_let(22, hv_arr(), view_init), pass_a, pass_a], "")
expect(twice.len()).to_equal(1)  # oracle: two enumerations of one lazy view recompute its pipeline
expect(twice[0].recomputed_work_bound.rendered_expression).to_equal("2 * length(items)")  # oracle: two passes over the source parameter
expect(twice[0].findings[0].stable_occurrence_id).to_equal("PERF-COST-001:lazy_view:subject:lazy_view")  # oracle: the view is named by its last visible name
expect(twice[0].candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: materializing once is a review decision
step("Enumerate it once only, then once inside a loop")
expect(run([hv_let(22, hv_arr(), view_init), pass_a], "").len()).to_equal(0)  # oracle: one enumeration computes the pipeline once
val looped = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_for(30, hv_named(31, "queries"), hv_block([pass_a])))], "")
expect(looped.len()).to_equal(1)  # oracle: one enumeration per loop iteration repeats the pipeline
expect(looped[0].recomputed_work_bound.rendered_expression).to_equal("1 * length(outer_loop) * length(items)")  # oracle: the loop bound is named outer_loop because the detector does not know the loop's collection
step("Enumerate it through a nested receiver chain, inside an argument call, in a loop header, and in a later let")
val nested = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_call(hv_call(view_a, "collect", [], hv_res(H_COLLECT)), "len", [], MethodResolution.Unresolved)), hv_stmt(hv_call(items, "zip", [hv_call(view_a, "collect", [], hv_res(H_COLLECT))], MethodResolution.Unresolved))], "")
expect(nested.len()).to_equal(1)  # oracle: a use buried in a receiver chain and a use inside an argument call both count
val header = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_for(30, view_a, hv_block([]))), hv_stmt(hv_for(31, view_a, hv_block([])))], "")
expect(header.len()).to_equal(1)  # oracle: iterating the view in a loop header is an enumeration
val later_let = run([hv_let(22, hv_arr(), view_init), hv_let(23, hv_arr(), hv_call(view_a, "collect", [], hv_res(H_COLLECT))), pass_a], "")
expect(later_let.len()).to_equal(1)  # oracle: a later let that enumerates the view counts like an expression statement
val later_unnamed = run([hv_let(22, hv_arr(), view_init), hv_let(23, hv_arr(), hv_call(hv_var(22), "collect", [], hv_res(H_COLLECT))), hv_let(24, hv_arr(), hv_call(hv_var(22), "collect", [], hv_res(H_COLLECT)))], "")
expect(later_unnamed[0].findings[0].stable_occurrence_id).to_equal("PERF-COST-001:lazy_view:subject:view_22")  # oracle: lets that use the view without naming it keep the default name
val bare_arg = run([hv_let(22, hv_arr(), view_init), pass_a, hv_stmt(hv_call(items, "zip", [view_a], MethodResolution.Unresolved))], "")
expect(bare_arg.len()).to_equal(1)  # oracle: a view passed bare as an argument is enumerated by the callee, so it counts as a second use
val bare_arg_only = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_call(items, "zip", [view_a], MethodResolution.Unresolved)), hv_stmt(hv_call(items, "zip", [hv_named(98, "other")], MethodResolution.Unresolved))], "")
expect(bare_arg_only.len()).to_equal(0)  # oracle: one bare use and an unrelated argument is a single enumeration
val bare_unnamed = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_call(items, "zip", [hv_var(22)], MethodResolution.Unresolved)), pass_a], "")
expect(bare_unnamed[0].findings[0].stable_occurrence_id).to_equal("PERF-COST-001:lazy_view:subject:lazy_view")  # oracle: an unnamed bare use does not hide the name from the named use
val twice_in_loops = run([hv_let(22, hv_arr(), view_init), hv_stmt(hv_for(30, hv_named(31, "queries"), hv_block([pass_a]))), hv_stmt(hv_for(32, hv_named(33, "other_queries"), hv_block([pass_a])))], "")
expect(twice_in_loops[0].recomputed_work_bound.rendered_expression).to_equal("2 * length(outer_loop) * length(items)")  # oracle: two loop-enumerations are charged as two passes per iteration
val unnamed_source = detect_hir_repeated_lazy_views_v1(hv_fn([hv_param(14, "records")], hv_block([hv_let(22, hv_arr(), hv_call(hv_call(hv_named(14, "records"), "sorted", [], MethodResolution.Unresolved), "iter", [], MethodResolution.Unresolved)), pass_a, pass_a]), ""), "rev-1", "dep-1", "src/views.spl", reg)
expect(unnamed_source[0].recomputed_work_bound.rendered_expression).to_equal("2 * length(items)")  # oracle: when the view source is not a plain variable the detector names it items instead of the real parameter
expect(unnamed_source[0].candidate.expected_old_text).to_equal("val lazy_view = items.iter()")  # oracle: the old text uses the same fallback name
step("Enumerate it through an unnamed variable reference, and mix in a different variable")
val unnamed_ref = hv_var(22)
val unnamed_use = hv_stmt(hv_call(unnamed_ref, "collect", [], hv_res(H_COLLECT)))
val unnamed = run([hv_let(22, hv_arr(), view_init), unnamed_use, unnamed_use], "")
expect(unnamed[0].findings[0].stable_occurrence_id).to_equal("PERF-COST-001:lazy_view:subject:view_22")  # oracle: a use with no name leaves the default view_<id> name
val other_use = hv_stmt(hv_call(hv_var(99), "collect", [], hv_res(H_COLLECT)))
val other_named = hv_stmt(hv_call(hv_named(98, "other"), "collect", [], hv_res(H_COLLECT)))
expect(run([hv_let(22, hv_arr(), view_init), other_use, other_named, pass_a], "").len()).to_equal(0)  # oracle: enumerations of other variables are not enumerations of this view
val assigned = HirStmt(kind: HirStmtKind.Assign(hv_named(40, "z"), None, view_a), span: hv_span(3))
expect(run([hv_let(22, hv_arr(), view_init), assigned, pass_a], "").len()).to_equal(0)  # oracle: an assignment statement is not scanned for enumerations
step("Scan a view that is enumerated inside a loop body by a non-expression statement")
val loop_with_let = hv_for(30, hv_named(31, "queries"), HirBlock(stmts: [hv_let(50, hv_arr(), hv_call(view_a, "collect", [], hv_res(H_COLLECT)))], has: false, value: hv_unit(), span: hv_span(3)))
expect(run([hv_let(22, hv_arr(), view_init), hv_stmt(loop_with_let)], "").len()).to_equal(0)  # oracle: only expression statements inside a loop body are scanned
```

</details>


</details>

#### decides what is a lazy view from the registry when the call resolved and from the spelling when it did not

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind a view with each kind of call and enumerate it twice
   - Expected: advice_count(hv_call(items, "iter", [], hv_res(H_ITER))) equals `1)  # oracle: a registered enumeration is a lazy view`
   - Expected: advice_count(hv_call(items, "anything", [], hv_res(H_LAZY))) equals `1)  # oracle: a registered operation that does not materialize is lazy whatev... (full value in folded executable source)`
   - Expected: advice_count(hv_call(items, "map", [], hv_res(H_MAP))) equals `0)  # oracle: a registered operation that materializes is not lazy`
   - Expected: advice_count(hv_call(items, "iter", [], hv_res(999))) equals `0)  # oracle: a call that resolved to a symbol the registry does not know is ... (full value in folded executable source)`
   - Expected: advice_count(hv_call(items, "iter", [], MethodResolution.Unresolved)) equals `1)  # oracle: an unresolved iter call is trusted by its spelling`
   - Expected: advice_count(hv_call(items, "view", [], MethodResolution.Unresolved)) equals `1)  # oracle: an unresolved view call is trusted by its spelling`
   - Expected: advice_count(hv_call(items, "sorted", [], MethodResolution.Unresolved)) equals `0)  # oracle: any other unresolved name is not a lazy view`
   - Expected: advice_count(hv_expr(HirExprKind.IntLit(1, None))) equals `0)  # oracle: a binding that is not a method call is never a lazy view`
- Run the detector on a nogc function
   - Expected: nogc[0].candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: materializing needs the heap, wh... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Bind a view with each kind of call and enumerate it twice")
val reg = hv_registry()
val items = hv_named(14, "items")
val params = [hv_param(14, "items")]
val view_a = hv_named(22, "lazy_view")
val pass_a = hv_stmt(hv_call(view_a, "collect", [], hv_res(H_COLLECT)))
val advice_count = fn(init: HirExpr) -> i64:
    detect_hir_repeated_lazy_views_v1(hv_fn(params, hv_block([hv_let(22, hv_arr(), init), pass_a, pass_a]), ""), "rev-1", "dep-1", "src/views.spl", reg).len()
expect(advice_count(hv_call(items, "iter", [], hv_res(H_ITER)))).to_equal(1)  # oracle: a registered enumeration is a lazy view
expect(advice_count(hv_call(items, "anything", [], hv_res(H_LAZY)))).to_equal(1)  # oracle: a registered operation that does not materialize is lazy whatever its name
expect(advice_count(hv_call(items, "map", [], hv_res(H_MAP)))).to_equal(0)  # oracle: a registered operation that materializes is not lazy
expect(advice_count(hv_call(items, "iter", [], hv_res(999)))).to_equal(0)  # oracle: a call that resolved to a symbol the registry does not know is not trusted by its spelling
expect(advice_count(hv_call(items, "iter", [], MethodResolution.Unresolved))).to_equal(1)  # oracle: an unresolved iter call is trusted by its spelling
expect(advice_count(hv_call(items, "view", [], MethodResolution.Unresolved))).to_equal(1)  # oracle: an unresolved view call is trusted by its spelling
expect(advice_count(hv_call(items, "sorted", [], MethodResolution.Unresolved))).to_equal(0)  # oracle: any other unresolved name is not a lazy view
expect(advice_count(hv_expr(HirExprKind.IntLit(1, None)))).to_equal(0)  # oracle: a binding that is not a method call is never a lazy view
step("Run the detector on a nogc function")
val nogc = detect_hir_repeated_lazy_views_v1(hv_fn(params, hv_block([hv_let(22, hv_arr(), hv_call(items, "iter", [], hv_res(H_ITER))), pass_a, pass_a]), "nogc"), "rev-1", "dep-1", "src/views.spl", reg)
expect(nogc[0].candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: materializing needs the heap, which a nogc function does not have
```

</details>

### HIR detector: nested key-matching scan

#### detects users.map(u -> orders.filter(o -> o.user_id == u.id)) and names its keys

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Detect the functional form with resolved calls and with a collect wrapper
   - Expected: found.len() equals `1)  # oracle: one nested scan, one finding`
   - Expected: found[0].recommended_strategy equals `RecommendedJoinStrategyKind.HashGroupByLookup)  # oracle: a functional map ov... (full value in folded executable source)`
   - Expected: found[0].tradeoff.preserves_grouped_shape is true
   - Expected: found[0].candidate.expected_old_text equals `"users.map(user -> orders.filter(...))")  # oracle: the text to replace is th... (full value in folded executable source)`
- Wrap both calls in iter() and collect(), and compare keys in the other order
   - Expected: wrapped.len() equals `1)  # oracle: iter, view and collect wrappers are transparent`
- Detect by spelling when the calls did not resolve, and by registry when a registered operation has another name
   - Expected: run(by_name, "moderate", "").len() equals `1)  # oracle: unresolved calls fall back to the spelling map and filter`
   - Expected: run(unknown_symbol, "moderate", "").len() equals `1)  # oracle: symbols the registry does not know keep the spelling-based deci... (full value in folded executable source)`
   - Expected: run(renamed, "moderate", "").len() equals `1)  # oracle: a registered map and filter are recognized by identity, not by ... (full value in folded executable source)`
- Apply a robust policy, then a nogc function
   - Expected: run(outer, "robust", "")[0].recommended_strategy equals `RecommendedJoinStrategyKind.SortedIndexLookup)  # oracle: the policy is passe... (full value in folded executable source)`
   - Expected: run(outer, "moderate", "nogc")[0].recommended_strategy equals `RecommendedJoinStrategyKind.RetainBoundedLinearScan)  # oracle: a nogc functi... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Detect the functional form with resolved calls and with a collect wrapper")
val reg = hv_registry()
val user_p = hv_param(31, "user")
val order_p = hv_param(32, "order")
val order_uid = hv_field(hv_named(32, "order"), "user_id")
val user_id = hv_field(hv_named(31, "user"), "id")
val eq = hv_binary(HirBinOp.Eq, order_uid, user_id)
val params = [hv_param(29, "users"), hv_param(30, "orders")]
val inner = hv_call(hv_named(30, "orders"), "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER))
val outer = hv_call(hv_named(29, "users"), "map", [hv_lambda([user_p], inner)], hv_res(H_MAP))
val run = fn(body: HirExpr, policy: text, region: text) -> [NestedKeyJoinAdviceV1]:
    detect_hir_nested_key_joins_v1(hv_fn(params, hv_block_tail([], body), region), "rev-1", "dep-1", "src/joins.spl", policy, reg)
val found = run(outer, "moderate", "")
expect(found.len()).to_equal(1)  # oracle: one nested scan, one finding
expect(found[0].recommended_strategy).to_equal(RecommendedJoinStrategyKind.HashGroupByLookup)  # oracle: a functional map over filter yields grouped sublists, so a grouped hash index
expect(found[0].tradeoff.preserves_grouped_shape).to_equal(true)  # oracle: S16 the per-outer sublists are kept
expect(found[0].tradeoff.hash_equality_assumptions[0]).to_contain("(order.user_id == user.id)")  # oracle: the keys are read from the comparison, inner key first
expect(found[0].finding.message).to_start_with("Nested key-matching scan in functional .map(...filter(...)...) pipeline")  # oracle: the style label names the functional form
expect(found[0].candidate.expected_old_text).to_equal("users.map(user -> orders.filter(...))")  # oracle: the text to replace is the map with its filter
step("Wrap both calls in iter() and collect(), and compare keys in the other order")
val iter_users = hv_call(hv_named(29, "users"), "iter", [], hv_res(H_ITER))
val iter_orders = hv_call(hv_named(30, "orders"), "view", [], hv_res(H_ITER))
val swapped = hv_binary(HirBinOp.Eq, user_id, order_uid)
val inner_wrapped = hv_call(hv_call(iter_orders, "filter", [hv_lambda([order_p], swapped)], hv_res(H_FILTER)), "collect", [], hv_res(H_COLLECT))
val outer_wrapped = hv_call(hv_call(iter_users, "map", [hv_lambda([user_p], inner_wrapped)], hv_res(H_MAP)), "collect", [], hv_res(H_COLLECT))
val wrapped = run(outer_wrapped, "moderate", "")
expect(wrapped.len()).to_equal(1)  # oracle: iter, view and collect wrappers are transparent
expect(wrapped[0].tradeoff.hash_equality_assumptions[0]).to_contain("(order.user_id == user.id)")  # oracle: swapping the comparison sides yields the same key pair
step("Detect by spelling when the calls did not resolve, and by registry when a registered operation has another name")
val by_name = hv_call(hv_named(29, "users"), "map", [hv_lambda([user_p], hv_call(hv_named(30, "orders"), "filter", [hv_lambda([order_p], eq)], MethodResolution.Unresolved))], MethodResolution.Unresolved)
expect(run(by_name, "moderate", "").len()).to_equal(1)  # oracle: unresolved calls fall back to the spelling map and filter
val unknown_symbol = hv_call(hv_named(29, "users"), "map", [hv_lambda([user_p], hv_call(hv_named(30, "orders"), "filter", [hv_lambda([order_p], eq)], hv_res(999)))], hv_res(998))
expect(run(unknown_symbol, "moderate", "").len()).to_equal(1)  # oracle: symbols the registry does not know keep the spelling-based decision
val renamed = hv_call(hv_named(29, "users"), "transform", [hv_lambda([user_p], hv_call(hv_named(30, "orders"), "select", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_MAP))
expect(run(renamed, "moderate", "").len()).to_equal(1)  # oracle: a registered map and filter are recognized by identity, not by name
step("Apply a robust policy, then a nogc function")
expect(run(outer, "robust", "")[0].recommended_strategy).to_equal(RecommendedJoinStrategyKind.SortedIndexLookup)  # oracle: the policy is passed through to the strategy choice
expect(run(outer, "moderate", "nogc")[0].recommended_strategy).to_equal(RecommendedJoinStrategyKind.RetainBoundedLinearScan)  # oracle: a nogc function is a fixed-memory scope, so no index is proposed
```

</details>

#### ignores scans that are not a one-to-one key comparison between two different collections

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Vary one aspect of the functional fixture at a time
   - Expected: count(make(users, orders, [user_p], [order_p], eq)) equals `1)  # oracle: the positive fixture is detected`
   - Expected: count(make(users, users, [user_p], [order_p], eq)) equals `0)  # oracle: filtering the collection being mapped is not a join of two coll... (full value in folded executable source)`
   - Expected: count(make(users, orders, [user_p, order_p], [order_p], eq)) equals `0)  # oracle: the outer lambda must take exactly one parameter`
   - Expected: count(make(users, orders, [user_p], [order_p, user_p], eq)) equals `0)  # oracle: the inner lambda must take exactly one parameter`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Lt, order_uid, user_id))) equals `0)  # oracle: only an equality is a key match`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_unit())) equals `0)  # oracle: a predicate that is not a comparison has no keys`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, order_uid, hv_named(77, "unrelated")))) equals `0)  # oracle: both sides must be keys of the two lambda parameters`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_named(77, "unrelated"), hv_named(78, "other")))) equals `0)  # oracle: neither side belongs to a lambda parameter`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_expr(HirExprKind.IntLit(1, None)), user_id))) equals `0)  # oracle: an expression that is not a variable access is not a key`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_field(hv_expr(HirExprKind.IntLit(1, None)), "x"), user_id))) equals `0)  # oracle: a field of a non-variable has no key path`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_var(32), hv_var(31)))) equals `1)  # oracle: bare parameter references are keys named by the parameter`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_var(77), user_id))) equals `0)  # oracle: a bare variable that is not the inner parameter is not an inner... (full value in folded executable source)`
   - Expected: count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, user_id, hv_named(77, "unrelated")))) equals `0)  # oracle: an outer key compared with something that is not an inner key i... (full value in folded executable source)`
   - Expected: count(make(users, hv_named(31, "user"), [user_p], [order_p], eq)) equals `0)  # oracle: filtering the outer lambda's own parameter is not a scan of a s... (full value in folded executable source)`
   - Expected: count(make(hv_call(users, "iter", [hv_unit()], MethodResolution.Unresolved), orders, [user_p], [order_p], eq)) equals `0)  # oracle: an iter call with an argument is not the plain iter adapter, so... (full value in folded executable source)`
   - Expected: count(make(hv_call(users, "collect", [], hv_res(H_COLLECT)), orders, [user_p], [order_p], eq)) equals `1)  # oracle: a collect call on a named collection is transparent`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], collected_filter)], hv_res(H_MAP))) equals `0)  # oracle: a collect call with an argument is not the plain collect adapte... (full value in folded executable source)`
   - Expected: count(hv_call(join_with_args, "len", [], MethodResolution.Unresolved)) equals `1)  # oracle: a collect call with an argument is not unwrapped, but the scan ... (full value in folded executable source)`
   - Expected: count(make(hv_expr(HirExprKind.IntLit(1, None)), orders, [user_p], [order_p], eq)) equals `0)  # oracle: an outer source that is not a variable has no name to index`
   - Expected: count(make(users, hv_expr(HirExprKind.IntLit(1, None)), [user_p], [order_p], eq)) equals `0)  # oracle: an inner source that is not a variable has no name to index`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [], hv_res(H_FILTER)))], hv_res(H_MAP))) equals `0)  # oracle: a filter without a predicate is not a scan`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "select", [hv_lambda([order_p], eq)], hv_res(H_MAP)))], hv_res(H_MAP))) equals `0)  # oracle: a registered non-filter named select is not a filter`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "sorted", [hv_lambda([order_p], eq)], MethodResolution.Unresolved))], hv_res(H_MAP))) equals `0)  # oracle: an unresolved call named neither filter nor map is not a filter`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_expr(HirExprKind.IntLit(1, None)))], hv_res(H_MAP))) equals `0)  # oracle: a lambda body that is not a method call is not a scan`
   - Expected: count(hv_call(users, "map", [hv_expr(HirExprKind.IntLit(1, None))], hv_res(H_MAP))) equals `0)  # oracle: a map argument that is not a lambda is not a scan`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_expr(HirExprKind.IntLit(1, None))], hv_res(H_FILTER)))], hv_res(H_MAP))) equals `0)  # oracle: a filter argument that is not a lambda is not a scan`
   - Expected: count(hv_call(users, "map", [], hv_res(H_MAP))) equals `0)  # oracle: a map with no argument cannot be a scan`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_MAP)))], hv_res(H_MAP))) equals `0)  # oracle: a registered non-filter named filter is not a filter`
   - Expected: count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_COLLECT))) equals `0)  # oracle: a registered non-map named map is not a map`
- Name the outer collection with an empty variable name
   - Expected: count(make(hv_named(29, ""), orders, [user_p], [order_p], eq)) equals `0)  # oracle: a collection with a blank name cannot be advised on`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Vary one aspect of the functional fixture at a time")
val reg = hv_registry()
val user_p = hv_param(31, "user")
val order_p = hv_param(32, "order")
val order_uid = hv_field(hv_named(32, "order"), "user_id")
val user_id = hv_field(hv_named(31, "user"), "id")
val eq = hv_binary(HirBinOp.Eq, order_uid, user_id)
val params = [hv_param(29, "users"), hv_param(30, "orders")]
val users = hv_named(29, "users")
val orders = hv_named(30, "orders")
val count = fn(body: HirExpr) -> i64:
    detect_hir_nested_key_joins_v1(hv_fn(params, hv_block_tail([], body), ""), "rev-1", "dep-1", "src/joins.spl", "moderate", reg).len()
val make = fn(outer_src: HirExpr, inner_src: HirExpr, outer_params: [HirParam], inner_params: [HirParam], pred: HirExpr) -> HirExpr:
    hv_call(outer_src, "map", [hv_lambda(outer_params, hv_call(inner_src, "filter", [hv_lambda(inner_params, pred)], hv_res(H_FILTER)))], hv_res(H_MAP))
expect(count(make(users, orders, [user_p], [order_p], eq))).to_equal(1)  # oracle: the positive fixture is detected
expect(count(make(users, users, [user_p], [order_p], eq))).to_equal(0)  # oracle: filtering the collection being mapped is not a join of two collections
expect(count(make(users, orders, [user_p, order_p], [order_p], eq))).to_equal(0)  # oracle: the outer lambda must take exactly one parameter
expect(count(make(users, orders, [user_p], [order_p, user_p], eq))).to_equal(0)  # oracle: the inner lambda must take exactly one parameter
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Lt, order_uid, user_id)))).to_equal(0)  # oracle: only an equality is a key match
expect(count(make(users, orders, [user_p], [order_p], hv_unit()))).to_equal(0)  # oracle: a predicate that is not a comparison has no keys
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, order_uid, hv_named(77, "unrelated"))))).to_equal(0)  # oracle: both sides must be keys of the two lambda parameters
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_named(77, "unrelated"), hv_named(78, "other"))))).to_equal(0)  # oracle: neither side belongs to a lambda parameter
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_expr(HirExprKind.IntLit(1, None)), user_id)))).to_equal(0)  # oracle: an expression that is not a variable access is not a key
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_field(hv_expr(HirExprKind.IntLit(1, None)), "x"), user_id)))).to_equal(0)  # oracle: a field of a non-variable has no key path
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_var(32), hv_var(31))))).to_equal(1)  # oracle: bare parameter references are keys named by the parameter
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, hv_var(77), user_id)))).to_equal(0)  # oracle: a bare variable that is not the inner parameter is not an inner key        expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, user_id, hv_named(77, "unrelated"))))).to_equal(0)  # oracle: an outer key compared with something that is not an inner key is not a join        expect(count(make(users, hv_named(31, "user"), [user_p], [order_p], eq))).to_equal(0)  # oracle: filtering the outer lambda's own parameter is not a scan of a second collection        expect(count(make(hv_call(users, "iter", [hv_unit()], MethodResolution.Unresolved), orders, [user_p], [order_p], eq))).to_equal(0)  # oracle: an iter call with an argument is not the plain iter adapter, so the source has no name        expect(count(make(hv_call(users, "collect", [], hv_res(H_COLLECT)), orders, [user_p], [order_p], eq))).to_equal(1)  # oracle: a collect call on a named collection is transparent        val collected_filter = hv_call(hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)), "collect", [hv_unit()], MethodResolution.Unresolved)        expect(count(hv_call(users, "map", [hv_lambda([user_p], collected_filter)], hv_res(H_MAP)))).to_equal(0)  # oracle: a collect call with an argument is not the plain collect adapter, so the filter is hidden        expect(count(hv_call(hv_call(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_MAP)), "collect", [hv_unit()], MethodResolution.Unresolved), "len", [], MethodResolution.Unresolved))).to_equal(1)  # oracle: a collect call with an argument is not unwrapped, but the scan still descends into its receiver
expect(count(make(users, orders, [user_p], [order_p], hv_binary(HirBinOp.Eq, user_id, hv_named(77, "unrelated"))))).to_equal(0)  # oracle: an outer key compared with something that is not an inner key is not a join
expect(count(make(users, hv_named(31, "user"), [user_p], [order_p], eq))).to_equal(0)  # oracle: filtering the outer lambda's own parameter is not a scan of a second collection
expect(count(make(hv_call(users, "iter", [hv_unit()], MethodResolution.Unresolved), orders, [user_p], [order_p], eq))).to_equal(0)  # oracle: an iter call with an argument is not the plain iter adapter, so the source has no name
expect(count(make(hv_call(users, "collect", [], hv_res(H_COLLECT)), orders, [user_p], [order_p], eq))).to_equal(1)  # oracle: a collect call on a named collection is transparent
val collected_filter = hv_call(hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)), "collect", [hv_unit()], MethodResolution.Unresolved)
expect(count(hv_call(users, "map", [hv_lambda([user_p], collected_filter)], hv_res(H_MAP)))).to_equal(0)  # oracle: a collect call with an argument is not the plain collect adapter, so the filter is hidden
val join_with_args = hv_call(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_MAP)), "collect", [hv_unit()], MethodResolution.Unresolved)
expect(count(hv_call(join_with_args, "len", [], MethodResolution.Unresolved))).to_equal(1)  # oracle: a collect call with an argument is not unwrapped, but the scan still descends into its receiver
expect(count(make(hv_expr(HirExprKind.IntLit(1, None)), orders, [user_p], [order_p], eq))).to_equal(0)  # oracle: an outer source that is not a variable has no name to index
expect(count(make(users, hv_expr(HirExprKind.IntLit(1, None)), [user_p], [order_p], eq))).to_equal(0)  # oracle: an inner source that is not a variable has no name to index
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [], hv_res(H_FILTER)))], hv_res(H_MAP)))).to_equal(0)  # oracle: a filter without a predicate is not a scan
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "select", [hv_lambda([order_p], eq)], hv_res(H_MAP)))], hv_res(H_MAP)))).to_equal(0)  # oracle: a registered non-filter named select is not a filter
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "sorted", [hv_lambda([order_p], eq)], MethodResolution.Unresolved))], hv_res(H_MAP)))).to_equal(0)  # oracle: an unresolved call named neither filter nor map is not a filter
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_expr(HirExprKind.IntLit(1, None)))], hv_res(H_MAP)))).to_equal(0)  # oracle: a lambda body that is not a method call is not a scan
expect(count(hv_call(users, "map", [hv_expr(HirExprKind.IntLit(1, None))], hv_res(H_MAP)))).to_equal(0)  # oracle: a map argument that is not a lambda is not a scan
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_expr(HirExprKind.IntLit(1, None))], hv_res(H_FILTER)))], hv_res(H_MAP)))).to_equal(0)  # oracle: a filter argument that is not a lambda is not a scan
expect(count(hv_call(users, "map", [], hv_res(H_MAP)))).to_equal(0)  # oracle: a map with no argument cannot be a scan
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_MAP)))], hv_res(H_MAP)))).to_equal(0)  # oracle: a registered non-filter named filter is not a filter
expect(count(hv_call(users, "map", [hv_lambda([user_p], hv_call(orders, "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_COLLECT)))).to_equal(0)  # oracle: a registered non-map named map is not a map
step("Name the outer collection with an empty variable name")
expect(count(make(hv_named(29, ""), orders, [user_p], [order_p], eq))).to_equal(0)  # oracle: a collection with a blank name cannot be advised on
```

</details>

<details>
<summary>Advanced: finds a join nested in other calls, loops and blocks, within the depth bound</summary>

#### finds a join nested in other calls, loops and blocks, within the depth bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Place the functional join as an argument, a receiver, a let, an assignment and a nested block statement
   - Expected: scan(hv_block([hv_stmt(hv_call(hv_unit(), "consume", [join], MethodResolution.Unresolved))])) equals `1)  # oracle: a join passed as an argument is found`
   - Expected: scan(hv_block([hv_stmt(hv_call(join, "len", [], MethodResolution.Unresolved))])) equals `1)  # oracle: a join used as a receiver is found`
   - Expected: scan(hv_block([hv_let(40, hv_arr(), join)])) equals `1)  # oracle: a join in a let initializer is found`
   - Expected: scan(hv_block([HirStmt(kind: HirStmtKind.Assign(hv_named(41, "z"), None, join), span: hv_span(3))])) equals `1)  # oracle: a join on the right of an assignment is found`
   - Expected: scan(hv_block([HirStmt(kind: HirStmtKind.Block(hv_block([hv_stmt(join)])), span: hv_span(3))])) equals `1)  # oracle: a join in a nested block statement is found`
   - Expected: scan(hv_block([hv_stmt(hv_expr(HirExprKind.Block(hv_block_tail([], join))))])) equals `1)  # oracle: a join in a block expression is found`
   - Expected: scan(hv_block([hv_stmt(hv_for(50, hv_named(51, "xs"), hv_block([hv_stmt(join)])))])) equals `1)  # oracle: a join inside a loop body is found`
   - Expected: scan(hv_block([hv_stmt(hv_for(50, hv_expr(HirExprKind.IntLit(1, None)), hv_block([hv_stmt(join)])))])) equals `1)  # oracle: a loop over an unnamed source still has its body scanned`
   - Expected: scan(hv_block([hv_stmt(hv_unit())])) equals `0)  # oracle: a body with no join has no finding`
- Nest the join 10 blocks deep, then 70 blocks deep
   - Expected: scan(hv_block_tail([], shallow)) equals `1)  # oracle: ten levels are well within the 128-level bound`
   - Expected: scan(hv_block_tail([], deep)) equals `0)  # oracle: below 128 levels of nesting the scan stops instead of recursing... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Place the functional join as an argument, a receiver, a let, an assignment and a nested block statement")
val reg = hv_registry()
val user_p = hv_param(31, "user")
val order_p = hv_param(32, "order")
val eq = hv_binary(HirBinOp.Eq, hv_field(hv_named(32, "order"), "user_id"), hv_field(hv_named(31, "user"), "id"))
val params = [hv_param(29, "users"), hv_param(30, "orders")]
val join = hv_call(hv_named(29, "users"), "map", [hv_lambda([user_p], hv_call(hv_named(30, "orders"), "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_MAP))
val scan = fn(body: HirBlock) -> i64:
    detect_hir_nested_key_joins_v1(hv_fn(params, body, ""), "rev-1", "dep-1", "src/joins.spl", "moderate", reg).len()
expect(scan(hv_block([hv_stmt(hv_call(hv_unit(), "consume", [join], MethodResolution.Unresolved))]))).to_equal(1)  # oracle: a join passed as an argument is found
expect(scan(hv_block([hv_stmt(hv_call(join, "len", [], MethodResolution.Unresolved))]))).to_equal(1)  # oracle: a join used as a receiver is found
expect(scan(hv_block([hv_let(40, hv_arr(), join)]))).to_equal(1)  # oracle: a join in a let initializer is found
expect(scan(hv_block([HirStmt(kind: HirStmtKind.Assign(hv_named(41, "z"), None, join), span: hv_span(3))]))).to_equal(1)  # oracle: a join on the right of an assignment is found
expect(scan(hv_block([HirStmt(kind: HirStmtKind.Block(hv_block([hv_stmt(join)])), span: hv_span(3))]))).to_equal(1)  # oracle: a join in a nested block statement is found
expect(scan(hv_block([hv_stmt(hv_expr(HirExprKind.Block(hv_block_tail([], join))))]))).to_equal(1)  # oracle: a join in a block expression is found
expect(scan(hv_block([hv_stmt(hv_for(50, hv_named(51, "xs"), hv_block([hv_stmt(join)])))]))).to_equal(1)  # oracle: a join inside a loop body is found
expect(scan(hv_block([hv_stmt(hv_for(50, hv_expr(HirExprKind.IntLit(1, None)), hv_block([hv_stmt(join)])))]))).to_equal(1)  # oracle: a loop over an unnamed source still has its body scanned
expect(scan(hv_block([hv_stmt(hv_unit())]))).to_equal(0)  # oracle: a body with no join has no finding
step("Nest the join 10 blocks deep, then 70 blocks deep")
var shallow = join
var level = 0
while level < 10:
    shallow = hv_expr(HirExprKind.Block(hv_block_tail([], shallow)))
    level = level + 1
expect(scan(hv_block_tail([], shallow))).to_equal(1)  # oracle: ten levels are well within the 128-level bound
var deep = join
level = 0
while level < 70:
    deep = hv_expr(HirExprKind.Block(hv_block_tail([], deep)))
    level = level + 1
expect(scan(hv_block_tail([], deep))).to_equal(0)  # oracle: below 128 levels of nesting the scan stops instead of recursing further
```

</details>


</details>

<details>
<summary>Advanced: detects nested loops that compare a key of the outer and the inner variable</summary>

#### detects nested loops that compare a key of the outer and the inner variable

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Detect `for u in users: for o in orders: if o.user_id == u.id` and read its shape
   - Expected: found.len() equals `1)  # oracle: one nested loop pair, one finding`
   - Expected: found[0].recommended_strategy equals `RecommendedJoinStrategyKind.HashEquiJoin)  # oracle: nested loops produce fla... (full value in folded executable source)`
   - Expected: found[0].tradeoff.preserves_grouped_shape is false
   - Expected: found[0].candidate.expected_old_text equals `"for outer in users:\n    for inner in orders")  # oracle: the text to replac... (full value in folded executable source)`
- Vary the inner body, the sources and the comparison
   - Expected: count(loops(users, orders, [], [])) equals `0)  # oracle: an empty inner body has no comparison`
   - Expected: count(loops(users, orders, [hv_stmt(hv_unit())], [])) equals `0)  # oracle: the first inner statement must be an if`
   - Expected: count(loops(users, orders, [HirStmt(kind: HirStmtKind.Let(SymbolId(id: 60), hv_arr(), hv_unit()), span: hv_span(3))], [])) equals `0)  # oracle: a let is not a comparison`
   - Expected: count(loops(users, orders, [if_stmt(hv_binary(HirBinOp.Lt, hv_field(hv_var(32), "user_id"), hv_field(hv_var(31), "id")))], [])) equals `0)  # oracle: only an equality is a key match`
   - Expected: count(loops(users, users, [if_stmt(eq)], [])) equals `0)  # oracle: an inner loop over the outer collection is not a join of two co... (full value in folded executable source)`
   - Expected: count(loops(hv_expr(HirExprKind.IntLit(1, None)), orders, [if_stmt(eq)], [])) equals `0)  # oracle: an outer source that is not a variable has no name`
   - Expected: count(loops(users, hv_expr(HirExprKind.IntLit(1, None)), [if_stmt(eq)], [])) equals `0)  # oracle: an inner source that is not a variable has no name`
   - Expected: count(loops(users, orders, [if_stmt(eq)], [hv_let(70, hv_arr(), hv_unit())])) equals `1)  # oracle: other statements before the inner loop do not hide it`
   - Expected: count(hv_for(31, users, hv_block([hv_stmt(hv_unit())]))) equals `0)  # oracle: a loop whose body has no inner loop has no join`
   - Expected: count(hv_for(31, hv_expr(HirExprKind.IntLit(1, None)), hv_block([hv_stmt(hv_unit())]))) equals `0)  # oracle: a loop over an unnamed source with an unremarkable body has no ... (full value in folded executable source)`
- Reuse parameter symbols as the loop variables
   - Expected: named_loops[0].candidate.expected_old_text equals `"for u in users:\n    for o in orders")  # oracle: the old text uses the know... (full value in folded executable source)`
- Nest the loop pair inside an outer loop and name the outer collection with an empty name
   - Expected: count(wrapper) equals `1)  # oracle: the scan descends into loop bodies`
   - Expected: count(loops(hv_named(29, ""), orders, [if_stmt(eq)], [])) equals `0)  # oracle: a collection with a blank name cannot be advised on`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Detect `for u in users: for o in orders: if o.user_id == u.id` and read its shape")
val reg = hv_registry()
val params = [hv_param(29, "users"), hv_param(30, "orders")]
val users = hv_named(29, "users")
val orders = hv_named(30, "orders")
val eq = hv_binary(HirBinOp.Eq, hv_field(hv_var(32), "user_id"), hv_field(hv_var(31), "id"))
val if_stmt = fn(cond: HirExpr) -> HirStmt:
    hv_stmt(hv_expr(HirExprKind.If(cond, hv_block([]), None)))
val loops = fn(outer_src: HirExpr, inner_src: HirExpr, inner_body: [HirStmt], extra: [HirStmt]) -> HirExpr:
    var stmts = extra
    stmts.push(hv_stmt(hv_for(32, inner_src, hv_block(inner_body))))
    hv_for(31, outer_src, hv_block(stmts))
val count = fn(e: HirExpr) -> i64:
    detect_hir_nested_key_joins_v1(hv_fn(params, hv_block([hv_stmt(e)]), ""), "rev-1", "dep-1", "src/joins.spl", "moderate", reg).len()
val found = detect_hir_nested_key_joins_v1(hv_fn(params, hv_block([hv_stmt(loops(users, orders, [if_stmt(eq)], []))]), ""), "rev-1", "dep-1", "src/joins.spl", "moderate", reg)
expect(found.len()).to_equal(1)  # oracle: one nested loop pair, one finding
expect(found[0].recommended_strategy).to_equal(RecommendedJoinStrategyKind.HashEquiJoin)  # oracle: nested loops produce flat pairs, so a flat equi-join
expect(found[0].tradeoff.preserves_grouped_shape).to_equal(false)  # oracle: a flat result has no sublists to preserve
expect(found[0].finding.message).to_contain("nested loop traversal")  # oracle: the style label names the imperative form
expect(found[0].tradeoff.hash_equality_assumptions[0]).to_contain("(inner.user_id == outer.id)")  # oracle: loop variables that are not parameters are named inner and outer
expect(found[0].candidate.expected_old_text).to_equal("for outer in users:\n    for inner in orders")  # oracle: the text to replace is the loop pair
step("Vary the inner body, the sources and the comparison")
expect(count(loops(users, orders, [], []))).to_equal(0)  # oracle: an empty inner body has no comparison
expect(count(loops(users, orders, [hv_stmt(hv_unit())], []))).to_equal(0)  # oracle: the first inner statement must be an if
expect(count(loops(users, orders, [HirStmt(kind: HirStmtKind.Let(SymbolId(id: 60), hv_arr(), hv_unit()), span: hv_span(3))], []))).to_equal(0)  # oracle: a let is not a comparison
expect(count(loops(users, orders, [if_stmt(hv_binary(HirBinOp.Lt, hv_field(hv_var(32), "user_id"), hv_field(hv_var(31), "id")))], []))).to_equal(0)  # oracle: only an equality is a key match
expect(count(loops(users, users, [if_stmt(eq)], []))).to_equal(0)  # oracle: an inner loop over the outer collection is not a join of two collections
expect(count(loops(hv_expr(HirExprKind.IntLit(1, None)), orders, [if_stmt(eq)], []))).to_equal(0)  # oracle: an outer source that is not a variable has no name
expect(count(loops(users, hv_expr(HirExprKind.IntLit(1, None)), [if_stmt(eq)], []))).to_equal(0)  # oracle: an inner source that is not a variable has no name
expect(count(loops(users, orders, [if_stmt(eq)], [hv_let(70, hv_arr(), hv_unit())]))).to_equal(1)  # oracle: other statements before the inner loop do not hide it
expect(count(hv_for(31, users, hv_block([hv_stmt(hv_unit())])))).to_equal(0)  # oracle: a loop whose body has no inner loop has no join
expect(count(hv_for(31, hv_expr(HirExprKind.IntLit(1, None)), hv_block([hv_stmt(hv_unit())])))).to_equal(0)  # oracle: a loop over an unnamed source with an unremarkable body has no finding
step("Reuse parameter symbols as the loop variables")
val named_loop_params = [hv_param(29, "users"), hv_param(30, "orders"), hv_param(31, "u"), hv_param(32, "o")]
val named_loops = detect_hir_nested_key_joins_v1(hv_fn(named_loop_params, hv_block([hv_stmt(loops(users, orders, [if_stmt(eq)], []))]), ""), "rev-1", "dep-1", "src/joins.spl", "moderate", reg)
expect(named_loops[0].tradeoff.hash_equality_assumptions[0]).to_contain("(o.user_id == u.id)")  # oracle: loop variables whose symbols have a known name are printed by that name
expect(named_loops[0].candidate.expected_old_text).to_equal("for u in users:\n    for o in orders")  # oracle: the old text uses the known names too
step("Nest the loop pair inside an outer loop and name the outer collection with an empty name")
val wrapper = hv_for(80, hv_named(81, "batches"), hv_block([hv_stmt(loops(users, orders, [if_stmt(eq)], []))]))
expect(count(wrapper)).to_equal(1)  # oracle: the scan descends into loop bodies
expect(count(loops(hv_named(29, ""), orders, [if_stmt(eq)], []))).to_equal(0)  # oracle: a collection with a blank name cannot be advised on
```

</details>


</details>

### HIR detector: combined findings

#### returns the findings of all three detectors in a fixed order

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a function containing an accumulator copy, a repeated lazy view and a functional join
   - Expected: codes.join(",") equals `"PERF-ALLOC-001,PERF-COST-001,PERF-ALLOC-001,PERF-ALG-001")  # oracle: accumu... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Analyze a function containing an accumulator copy, a repeated lazy view and a functional join")
val reg = hv_registry()
val acc = hv_named(15, "acc")
val item = hv_named(16, "item")
val concat = hv_binary(HirBinOp.Concat, acc, item)
val view_a = hv_named(22, "lazy_view")
val pass_a = hv_stmt(hv_call(view_a, "collect", [], hv_res(H_COLLECT)))
val order_p = hv_param(32, "order")
val user_p = hv_param(31, "user")
val eq = hv_binary(HirBinOp.Eq, hv_field(hv_named(32, "order"), "user_id"), hv_field(hv_named(31, "user"), "id"))
val join = hv_call(hv_named(29, "users"), "map", [hv_lambda([user_p], hv_call(hv_named(30, "orders"), "filter", [hv_lambda([order_p], eq)], hv_res(H_FILTER)))], hv_res(H_MAP))
val params = [hv_param(14, "items"), hv_param(29, "users"), hv_param(30, "orders")]
val body = hv_block_tail([
    hv_let(15, hv_arr(), hv_unit()),
    hv_stmt(hv_for(16, hv_named(14, "items"), hv_block([HirStmt(kind: HirStmtKind.Assign(acc, None, concat), span: hv_span(3))]))),
    hv_let(22, hv_arr(), hv_call(hv_named(14, "items"), "iter", [], hv_res(H_ITER))),
    pass_a, pass_a
], join)
val findings = analyze_hir_algorithm_redesigns_v1(hv_fn(params, body, ""), "rev-1", "dep-1", "src/all.spl", "moderate", reg)
var codes: [text] = []
for f in findings:
    codes.push(f.rule_code)
expect(codes.join(",")).to_equal("PERF-ALLOC-001,PERF-COST-001,PERF-ALLOC-001,PERF-ALG-001")  # oracle: accumulator first, then both lazy-view findings, then the join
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

- `REQ-010`
- `REQ-012`
- `REQ-023`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `1ca041b3068e67d775c417e72575ec23a59ece378650b5e9dac519168da4ea15`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1ca041b3068e67d775c417e72575ec23a59ece378650b5e9dac519168da4ea15`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1ca041b3068e67d775c417e72575ec23a59ece378650b5e9dac519168da4ea15`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/compiler/semantics/algorithm_redesign_advisor_hir_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/algorithm_redesign_advisor_hir_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/algorithm_redesign_advisor_hir_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
<!-- sspec-maintain:scorecard:end -->
