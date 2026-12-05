# perf_cost_summary_hir_model_spec

> Executable specification of the HIR-to-cost-model builder in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_cost_summary_hir_model_spec

Executable specification of the HIR-to-cost-model builder in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the HIR-to-cost-model builder in
`src/compiler/35.semantics/perf/cost_summary_v1.spl`
(`build_hir_perf_function_model_with_symbols_v1`). The single-parse pipeline
hands the builder a function plus the symbols and callee parameter names that
the module knows, and the builder produces the structural model that the
summarizer evaluates. This spec covers the constructs the first HIR spec does
not: receiver types recovered from parameters, lets and names, the conservative
fallback cost of well-known collection methods, `if` chains and `match`,
calls to named callees with positional, named and surplus arguments, returns,
and pass-through expressions. Audience: owners of
`src/compiler/35.semantics/perf/` and of the module propagation that feeds it.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.spl`.
Scenarios build `HirFunction` values by hand, run the builder and then the
summarizer, and read the work bound as text or the unresolved terms. Callee
summaries are produced by summarizing a small callee model first.

## Compatibility and limitations
The registry is empty in this spec, so every collection method goes through the
fallback table. Registered-method behavior is specified in
`perf_cost_summary_hir_spec.spl`. Branch costs render with `max(...)`, which is
how the composer reports two sides that neither dominates.

## Verification guidance and troubleshooting
An `unresolved_method_*` term where a fallback cost is expected means the
receiver kind was not recovered: the receiver has no type of its own, and the
builder looks it up by symbol and then by name. A callee argument that prints as
`arg<i>` means the callee's formal names were not supplied.

## Scenarios

### receiver types recovered for fallback costs

#### recovers an untyped receiver from its parameter, its let, or its name

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call contains on receivers that carry no type of their own
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(by_param, "contains", [arg]))) equals `"items.length")  # oracle: a bare variable whose symbol is an array parameter... (full value in folded executable source)`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(by_name, "contains", [arg]))) equals `"items.length")  # oracle: a named variable with an unknown symbol is found b... (full value in folded executable source)`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(by_symbol, "contains", [arg]))) equals `"alias.length")  # oracle: a named variable whose symbol is a parameter is ty... (full value in folded executable source)`
   - Expected: hc_work([], hc_block([let_stmt, hc_stmt(hc_call(by_let, "contains", [arg]))])) equals `"sym_50.length + 1")  # oracle: a variable declared by a let is typed by the ... (full value in folded executable source)`
- Call contains on receivers that cannot be typed
   - Expected: hc_run([hc_items()], hc_one_stmt(hc_call(unknown_var, "contains", [arg]))).summary.unresolved_terms equals `["unresolved_method_contains"])  # oracle: a variable with no known type stay... (full value in folded executable source)`
   - Expected: hc_run([hc_items()], hc_one_stmt(hc_call(unknown_named, "contains", [arg]))).summary.unresolved_terms equals `["unresolved_method_contains"])  # oracle: a name that is not a parameter sta... (full value in folded executable source)`
   - Expected: hc_run([hc_items()], hc_one_stmt(hc_call(literal, "contains", [arg]))).summary.unresolved_terms equals `["unresolved_method_contains"])  # oracle: an untyped literal has no receiver... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call contains on receivers that carry no type of their own")
val arg = hc_one()
val by_param = hc_untyped(HirExprKind.Var(SymbolId(id: 102)))
expect(hc_work([hc_items()], hc_one_stmt(hc_call(by_param, "contains", [arg])))).to_equal("items.length")  # oracle: a bare variable whose symbol is an array parameter is an array receiver, so contains is one scan
val by_name = hc_untyped(HirExprKind.NamedVar(SymbolId(id: 777), "items"))
expect(hc_work([hc_items()], hc_one_stmt(hc_call(by_name, "contains", [arg])))).to_equal("items.length")  # oracle: a named variable with an unknown symbol is found by its name among the parameters
val by_symbol = hc_untyped(HirExprKind.NamedVar(SymbolId(id: 102), "alias"))
expect(hc_work([hc_items()], hc_one_stmt(hc_call(by_symbol, "contains", [arg])))).to_equal("alias.length")  # oracle: a named variable whose symbol is a parameter is typed by the symbol, and sized by the name it is written with
val let_stmt = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 50), hc_arr(), hc_unit()), span: hc_span(2))
val by_let = hc_untyped(HirExprKind.Var(SymbolId(id: 50)))
expect(hc_work([], hc_block([let_stmt, hc_stmt(hc_call(by_let, "contains", [arg]))]))).to_equal("sym_50.length + 1")  # oracle: a variable declared by a let is typed by the let, and is sized by its symbol id because the let carries no name
step("Call contains on receivers that cannot be typed")
val unknown_var = hc_untyped(HirExprKind.Var(SymbolId(id: 999)))
expect(hc_run([hc_items()], hc_one_stmt(hc_call(unknown_var, "contains", [arg]))).summary.unresolved_terms).to_equal(["unresolved_method_contains"])  # oracle: a variable with no known type stays unresolved
val unknown_named = hc_untyped(HirExprKind.NamedVar(SymbolId(id: 998), "nowhere"))
expect(hc_run([hc_items()], hc_one_stmt(hc_call(unknown_named, "contains", [arg]))).summary.unresolved_terms).to_equal(["unresolved_method_contains"])  # oracle: a name that is not a parameter stays unresolved
val literal = hc_untyped(HirExprKind.IntLit(3, None))
expect(hc_run([hc_items()], hc_one_stmt(hc_call(literal, "contains", [arg]))).summary.unresolved_terms).to_equal(["unresolved_method_contains"])  # oracle: an untyped literal has no receiver type to recover
```

</details>

#### classifies receivers by type kind, seeing through references

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call len through parameters of each type
   - Expected: hc_work([hc_param(5, "c", pair.0)], hc_one_stmt(hc_call(recv, "len", []))) equals `pair.1)  # oracle: len is one step on slices, dicts and references or isolate... (full value in folded executable source)`
   - Expected: hc_run([text_param], hc_one_stmt(hc_call(text_recv, "len", []))).summary.unresolved_terms equals `["unresolved_method_len"])  # oracle: text and user types are not covered by ... (full value in folded executable source)`
   - Expected: hc_run([named_param], hc_one_stmt(hc_call(named_recv, "len", []))).summary.unresolved_terms equals `["unresolved_method_len"])  # oracle: a user-defined receiver is never assume... (full value in folded executable source)`
   - Expected: hc_run([fn_param], hc_one_stmt(hc_call(fn_recv, "len", []))).summary.unresolved_terms equals `["unresolved_method_len"])  # oracle: a function-typed receiver is not a coll... (full value in folded executable source)`
   - Expected: arg.span.line equals `3)  # oracle: fixtures are built at line 3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call len through parameters of each type")
val arg = hc_one()
val kinds: [(HirType, text)] = [
    (hc_type(HirTypeKind.Slice(hc_i64())), "1"),
    (hc_type(HirTypeKind.Dict(hc_i64(), hc_i64())), "1"),
    (hc_type(HirTypeKind.Ref(hc_arr(), false)), "1"),
    (hc_type(HirTypeKind.Isolated(hc_arr())), "1")
]
for pair in kinds:
    val recv = hc_untyped(HirExprKind.Var(SymbolId(id: 5)))
    expect(hc_work([hc_param(5, "c", pair.0)], hc_one_stmt(hc_call(recv, "len", [])))).to_equal(pair.1)  # oracle: len is one step on slices, dicts and references or isolated wrappers of them
val text_param = hc_param(5, "s", hc_type(HirTypeKind.Str))
val named_param = hc_param(6, "n", hc_type(HirTypeKind.Named(SymbolId(id: 77), [])))
val text_recv = hc_untyped(HirExprKind.Var(SymbolId(id: 5)))
val named_recv = hc_untyped(HirExprKind.Var(SymbolId(id: 6)))
expect(hc_run([text_param], hc_one_stmt(hc_call(text_recv, "len", []))).summary.unresolved_terms).to_equal(["unresolved_method_len"])  # oracle: text and user types are not covered by the fallback table
expect(hc_run([named_param], hc_one_stmt(hc_call(named_recv, "len", []))).summary.unresolved_terms).to_equal(["unresolved_method_len"])  # oracle: a user-defined receiver is never assumed to be a collection
val fn_param = hc_param(7, "f", hc_type(HirTypeKind.Function([], hc_i64(), [])))
val fn_recv = hc_untyped(HirExprKind.Var(SymbolId(id: 7)))
expect(hc_run([fn_param], hc_one_stmt(hc_call(fn_recv, "len", []))).summary.unresolved_terms).to_equal(["unresolved_method_len"])  # oracle: a function-typed receiver is not a collection either
expect(arg.span.line).to_equal(3)  # oracle: fixtures are built at line 3
```

</details>

### fallback costs of well-known methods

#### charges arrays and slices a scan for search methods and one step for size queries

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call each listed method on an array parameter
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(items, "contains", [arg]))) equals `"items.length")  # oracle: contains scans the receiver`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(items, "index_of", [arg]))) equals `"items.length")  # oracle: index_of scans the receiver`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(items, "find", [arg]))) equals `"items.length")  # oracle: find scans the receiver`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(items, "len", []))) equals `"1")  # oracle: len is one step`
   - Expected: hc_work([hc_items()], hc_one_stmt(hc_call(items, "is_empty", []))) equals `"1")  # oracle: is_empty is one step`
   - Expected: hc_run([hc_items()], hc_one_stmt(hc_call(items, "sort_in_place", []))).summary.unresolved_terms equals `["unresolved_method_sort_in_place"])  # oracle: a method the table does not l... (full value in folded executable source)`
- Call a search method on a slice parameter
   - Expected: hc_work([slice_param], hc_one_stmt(hc_call(slice_expr, "contains", [arg]))) equals `"view.length")  # oracle: slices share the array fallback`
   - Expected: slice_recv.span.line equals `3)  # oracle: fixtures are built at line 3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call each listed method on an array parameter")
val items = hc_typed(HirExprKind.NamedVar(SymbolId(id: 102), "items"))
val arg = hc_one()
expect(hc_work([hc_items()], hc_one_stmt(hc_call(items, "contains", [arg])))).to_equal("items.length")  # oracle: contains scans the receiver
expect(hc_work([hc_items()], hc_one_stmt(hc_call(items, "index_of", [arg])))).to_equal("items.length")  # oracle: index_of scans the receiver
expect(hc_work([hc_items()], hc_one_stmt(hc_call(items, "find", [arg])))).to_equal("items.length")  # oracle: find scans the receiver
expect(hc_work([hc_items()], hc_one_stmt(hc_call(items, "len", [])))).to_equal("1")  # oracle: len is one step
expect(hc_work([hc_items()], hc_one_stmt(hc_call(items, "is_empty", [])))).to_equal("1")  # oracle: is_empty is one step
expect(hc_run([hc_items()], hc_one_stmt(hc_call(items, "sort_in_place", []))).summary.unresolved_terms).to_equal(["unresolved_method_sort_in_place"])  # oracle: a method the table does not list is unresolved, not guessed
step("Call a search method on a slice parameter")
val slice_param = hc_param(8, "view", hc_type(HirTypeKind.Slice(hc_i64())))
val slice_recv = hc_typed(HirExprKind.NamedVar(SymbolId(id: 8), "view"))
val slice_expr = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 8), "view"), has_type_: true, type_: hc_type(HirTypeKind.Slice(hc_i64())), span: hc_span(3))
expect(hc_work([slice_param], hc_one_stmt(hc_call(slice_expr, "contains", [arg])))).to_equal("view.length")  # oracle: slices share the array fallback
expect(slice_recv.span.line).to_equal(3)  # oracle: fixtures are built at line 3
```

</details>

#### charges dictionaries one step for each listed method

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call each listed method on a dict parameter, then an unlisted one
   - Expected: hc_work([dict_param], hc_one_stmt(hc_call(dict_recv, name, [arg]))) equals `"1")  # oracle: every listed dictionary method is a constant-time lookup`
   - Expected: hc_run([dict_param], hc_one_stmt(hc_call(dict_recv, "values", []))).summary.unresolved_terms equals `["unresolved_method_values"])  # oracle: a dictionary method outside the tabl... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call each listed method on a dict parameter, then an unlisted one")
val dict_t = hc_type(HirTypeKind.Dict(hc_i64(), hc_i64()))
val dict_param = hc_param(9, "table", dict_t)
val dict_recv = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 9), "table"), has_type_: true, type_: dict_t, span: hc_span(3))
val arg = hc_one()
val listed = ["contains", "contains_key", "has", "get", "len", "is_empty"]
for name in listed:
    expect(hc_work([dict_param], hc_one_stmt(hc_call(dict_recv, name, [arg])))).to_equal("1")  # oracle: every listed dictionary method is a constant-time lookup
expect(hc_run([dict_param], hc_one_stmt(hc_call(dict_recv, "values", []))).summary.unresolved_terms).to_equal(["unresolved_method_values"])  # oracle: a dictionary method outside the table is unresolved
```

</details>

### multi-way control flow

#### models if chains and match as nested branches with their conditions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Model chains with no arms, arms only, and arms plus an else
   - Expected: hc_work([], hc_one_stmt(empty_chain)) equals `"0")  # oracle: a chain with nothing in it costs nothing`
   - Expected: hc_work([], hc_one_stmt(one_arm)) equals `"2")  # oracle: a single arm is its condition and its one-step body`
   - Expected: hc_work([], hc_one_stmt(two_arms_else)) equals `"4")  # oracle: two arms and an else are folded into nested branches, each br... (full value in folded executable source)`
   - Expected: hc_work([], hc_one_stmt(else_only)) equals `"1")  # oracle: a chain with only an else is that block`
- Model match with no arms and with arms
   - Expected: hc_work([], hc_one_stmt(hc_typed(HirExprKind.MatchCase(scrutinee, [])))) equals `"1")  # oracle: a match with no arms costs its scrutinee`
   - Expected: hc_work([], hc_one_stmt(hc_typed(HirExprKind.MatchCase(scrutinee, [match_arm])))) equals `"2")  # oracle: a one-arm match is its scrutinee and the arm's body`
   - Expected: hc_work([], hc_one_stmt(three)) equals `"4")  # oracle: three equal one-step arms nest as two branches, each adding o... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Model chains with no arms, arms only, and arms plus an else")
val cond = hc_typed(HirExprKind.BoolLit(true))
val arm = HirIfArm(cond: cond, then_: hc_step_block(), span: hc_span(4))
val empty_chain = hc_typed(HirExprKind.IfChain([], None))
expect(hc_work([], hc_one_stmt(empty_chain))).to_equal("0")  # oracle: a chain with nothing in it costs nothing
val one_arm = hc_typed(HirExprKind.IfChain([arm], None))
expect(hc_work([], hc_one_stmt(one_arm))).to_equal("2")  # oracle: a single arm is its condition and its one-step body
val two_arms_else = hc_typed(HirExprKind.IfChain([arm, arm], Some(hc_step_block())))
expect(hc_work([], hc_one_stmt(two_arms_else))).to_equal("4")  # oracle: two arms and an else are folded into nested branches, each branch paying one for the test and the larger side being one body plus its condition
val else_only = hc_typed(HirExprKind.IfChain([], Some(hc_step_block())))
expect(hc_work([], hc_one_stmt(else_only))).to_equal("1")  # oracle: a chain with only an else is that block
step("Model match with no arms and with arms")
val scrutinee = hc_typed(HirExprKind.IntLit(1, None))
expect(hc_work([], hc_one_stmt(hc_typed(HirExprKind.MatchCase(scrutinee, []))))).to_equal("1")  # oracle: a match with no arms costs its scrutinee
val wildcard = HirPattern(kind: HirPatternKind.Wildcard)
val match_arm = HirMatchArm(pattern: wildcard, has_guard: false, guard: hc_unit(), body: hc_step_block(), span: hc_span(5))
expect(hc_work([], hc_one_stmt(hc_typed(HirExprKind.MatchCase(scrutinee, [match_arm]))))).to_equal("2")  # oracle: a one-arm match is its scrutinee and the arm's body
val three = hc_typed(HirExprKind.MatchCase(scrutinee, [match_arm, match_arm, match_arm]))
expect(hc_work([], hc_one_stmt(three))).to_equal("4")  # oracle: three equal one-step arms nest as two branches, each adding one test over the larger side (1 + 1 + 1), plus the scrutinee step
```

</details>

### calls to named callees

#### binds actual sizes to the callee's formal names, named arguments, and surplus positions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize a callee, then call it positionally, by name, and with a surplus argument
   - Expected: summarize_function_model_v1(pos_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"items.length + 1")  # oracle: the actual size replaces the formal n; the arg... (full value in folded executable source)`
   - Expected: summarize_function_model_v1(named_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"items.length + 1")  # oracle: an argument written with its formal name needs... (full value in folded executable source)`
   - Expected: summarize_function_model_v1(blank_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"items.length + 1")  # oracle: a blank argument name falls back to the position`
   - Expected: summarize_function_model_v1(surplus_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"items.length + 2")  # oracle: the second argument has no formal and is bound... (full value in folded executable source)`
   - Expected: summarize_function_model_v1(no_formals, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"n + 1")  # oracle: without formal names the actual is bound to arg0, so the ... (full value in folded executable source)`
- Call a callee with no arguments
   - Expected: summarize_function_model_v1(none_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression equals `"n")  # oracle: a call with no arguments is just the callee's bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Summarize a callee, then call it positionally, by name, and with a surplus argument")
val callee_model = PerfFunctionModelV1(
    function_id: "g", function_symbol_id: 1, file: "src/model.spl", primary_span: hc_span(1),
    semantic_revision: "rev-1",
    size_parameters: [SizeParameterV1(param_name: "n", measure: SizeMeasureKind.Length, canonical_var: "")],
    size_relations: [], callback_cost_parameters: [], effects_summary_id: "fx",
    output_cardinality: CostExprV1.Const(1),
    body: PerfBodyNodeV1.LoopRegion(
        PerfLoopShapeV1.LinearScan(CostExprV1.Size("n", SizeMeasureKind.Length)), PerfBodyNodeV1.StepWork(CostExprV1.Const(1), "step", hc_span(2)), hc_span(2)))
var callees: Dict<text, FunctionCostSummaryV1> = {}
callees["g"] = summarize_function_model_v1(callee_model, {}, default_perf_summarizer_config_v1()).summary
val g_ref = hc_typed(HirExprKind.NamedVar(SymbolId(id: 300), "g"))
val items_ref = hc_typed(HirExprKind.NamedVar(SymbolId(id: 102), "items"))
var formals: Dict<text, [text]> = {}
formals["g"] = ["n"]
val positional = hc_typed(HirExprKind.Call(g_ref, [HirCallArg(has_name: false, name: "", value: items_ref, span: hc_span(3))], []))
val pos_model = hc_model([hc_items()], hc_one_stmt(positional), {}, formals)
expect(summarize_function_model_v1(pos_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("items.length + 1")  # oracle: the actual size replaces the formal n; the argument evaluation is one more step
val by_name = hc_typed(HirExprKind.Call(g_ref, [HirCallArg(has_name: true, name: "n", value: items_ref, span: hc_span(3))], []))
val named_model = hc_model([hc_items()], hc_one_stmt(by_name), {}, {})
expect(summarize_function_model_v1(named_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("items.length + 1")  # oracle: an argument written with its formal name needs no formals table
val blank_name = hc_typed(HirExprKind.Call(g_ref, [HirCallArg(has_name: true, name: "", value: items_ref, span: hc_span(3))], []))
val blank_model = hc_model([hc_items()], hc_one_stmt(blank_name), {}, formals)
expect(summarize_function_model_v1(blank_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("items.length + 1")  # oracle: a blank argument name falls back to the position
val surplus = hc_typed(HirExprKind.Call(g_ref, [HirCallArg(has_name: false, name: "", value: items_ref, span: hc_span(3)), HirCallArg(has_name: false, name: "", value: items_ref, span: hc_span(3))], []))
val surplus_model = hc_model([hc_items()], hc_one_stmt(surplus), {}, formals)
expect(summarize_function_model_v1(surplus_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("items.length + 2")  # oracle: the second argument has no formal and is bound to arg1, which the callee ignores, and its evaluation adds a step
val no_formals = hc_model([hc_items()], hc_one_stmt(positional), {}, {})
expect(summarize_function_model_v1(no_formals, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("n + 1")  # oracle: without formal names the actual is bound to arg0, so the callee's n stays free
step("Call a callee with no arguments")
val none = hc_typed(HirExprKind.Call(g_ref, [], []))
val none_model = hc_model([], hc_one_stmt(none), {}, {})
expect(summarize_function_model_v1(none_model, callees, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_equal("n")  # oracle: a call with no arguments is just the callee's bound
```

</details>

#### resolves callee names through known symbols and leaves other callees to their arguments

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call through a bare symbol known to the module
   - Expected: summarize_function_model_v1(through_known, {}, default_perf_summarizer_config_v1()).summary.unresolved_terms equals `["unresolved_callee_helper"])  # oracle: the bare symbol is named from the mo... (full value in folded executable source)`
   - Expected: summarize_function_model_v1(unknown_bare, {}, default_perf_summarizer_config_v1()).summary.unresolved_terms equals `[])  # oracle: a symbol with no known name is not a named callee, so only its... (full value in folded executable source)`
- Call an expression that is not a name, with and without arguments


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Call through a bare symbol known to the module")
val bare = hc_untyped(HirExprKind.Var(SymbolId(id: 400)))
var known: Dict<i64, text> = {}
known[400] = "helper"
val through_known = hc_model([], hc_one_stmt(hc_typed(HirExprKind.Call(bare, [], []))), known, {})
expect(summarize_function_model_v1(through_known, {}, default_perf_summarizer_config_v1()).summary.unresolved_terms).to_equal(["unresolved_callee_helper"])  # oracle: the bare symbol is named from the module's symbol table and the missing callee is reported by that name
val unknown_bare = hc_model([], hc_one_stmt(hc_typed(HirExprKind.Call(bare, [], []))), {}, {})
expect(summarize_function_model_v1(unknown_bare, {}, default_perf_summarizer_config_v1()).summary.unresolved_terms).to_equal([])  # oracle: a symbol with no known name is not a named callee, so only its own step is charged
step("Call an expression that is not a name, with and without arguments")
val computed = hc_call(hc_unit(), "pick", [])
val no_args = hc_model([], hc_one_stmt(hc_typed(HirExprKind.Call(computed, [], []))), {}, {})
expect(summarize_function_model_v1(no_args, {}, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_contain("unknown(unresolved_method_pick)")  # oracle: with no arguments only the callee expression is evaluated
val with_args = hc_model([], hc_one_stmt(hc_typed(HirExprKind.Call(computed, [HirCallArg(has_name: false, name: "", value: hc_one(), span: hc_span(3)), HirCallArg(has_name: false, name: "", value: hc_one(), span: hc_span(3))], []))), {}, {})
expect(summarize_function_model_v1(with_args, {}, default_perf_summarizer_config_v1()).summary.resource_bounds[0].rendered_expression).to_contain("unknown(unresolved_method_pick)")  # oracle: arguments and the callee expression are evaluated in sequence
```

</details>

### pass-through expressions

#### charges returns and walks through unary, cast, as and conversion wrappers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Return with and without a value
   - Expected: hc_work([], hc_one_stmt(hc_typed(HirExprKind.Return(None)))) equals `"1")  # oracle: a bare return is one step`
   - Expected: hc_work([], hc_one_stmt(hc_typed(HirExprKind.Return(Some(hc_one()))))) equals `"1")  # oracle: a return with a value costs that value`
- Wrap one step in each pass-through expression
   - Expected: hc_work([], hc_one_stmt(w)) equals `"1")  # oracle: a wrapper adds no cost of its own over what it wraps`
- Read a named variable
   - Expected: hc_work([], hc_one_stmt(named)) equals `"1")  # oracle: reading a variable is one step`
   - Expected: hc_sym_names(model) equals `"items")  # oracle: only collection parameters become size parameters`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Return with and without a value")
expect(hc_work([], hc_one_stmt(hc_typed(HirExprKind.Return(None))))).to_equal("1")  # oracle: a bare return is one step
expect(hc_work([], hc_one_stmt(hc_typed(HirExprKind.Return(Some(hc_one())))))).to_equal("1")  # oracle: a return with a value costs that value
step("Wrap one step in each pass-through expression")
val target = hc_i64()
val wrappers: [HirExpr] = [
    hc_typed(HirExprKind.Unary(HirUnaryOp.Neg, hc_one())),
    hc_typed(HirExprKind.Cast(hc_one(), target)),
    hc_typed(HirExprKind.As(hc_one(), target)),
    hc_typed(HirExprKind.ConvertCall(hc_one(), target)),
    hc_typed(HirExprKind.Block(hc_step_block()))
]
for w in wrappers:
    expect(hc_work([], hc_one_stmt(w))).to_equal("1")  # oracle: a wrapper adds no cost of its own over what it wraps
step("Read a named variable")
val named = hc_typed(HirExprKind.NamedVar(SymbolId(id: 31), "x"))
expect(hc_work([], hc_one_stmt(named))).to_equal("1")  # oracle: reading a variable is one step
val model = hc_model([hc_items()], hc_one_stmt(named), {}, {})
expect(hc_sym_names(model)).to_equal("items")  # oracle: only collection parameters become size parameters
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
- `REQ-016`
- `REQ-019`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f521df358f6abb314c861a796e0b035313bf71e6b8a2e47c2fc487eb67b94c55`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f521df358f6abb314c861a796e0b035313bf71e6b8a2e47c2fc487eb67b94c55`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f521df358f6abb314c861a796e0b035313bf71e6b8a2e47c2fc487eb67b94c55`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_model_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
