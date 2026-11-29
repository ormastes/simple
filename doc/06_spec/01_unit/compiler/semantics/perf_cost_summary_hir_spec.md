# perf_cost_summary_hir_spec

> Executable specification of how typed HIR becomes a cost model in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_cost_summary_hir_spec

Executable specification of how typed HIR becomes a cost model in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_cost_summary_hir_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of how typed HIR becomes a cost model in
`src/compiler/35.semantics/perf/cost_summary_v1.spl` (`summarize_hir_function_v1`).
The summarizer walks a `HirFunction` with an explicit task stack, turns loops,
branches and collection method calls into model nodes, and then runs the same
bound composition as the structural model. Collection method costs come from
the operation registry and only when the call resolved to a registered symbol
whose contract (argument count, receiver kind) matches the call.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint that
feeds HIR to the summarizer.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_cost_summary_hir_spec.spl`.
Scenarios build `HirFunction` values by hand and read the work bound as text.
The model-level composition rules are specified in
`perf_cost_summary_model_spec.spl`.

## Compatibility and limitations
Parameters are the only named sizes: an array, slice or dict parameter is sized
by its length, a text parameter by its bytes, a function-typed parameter is a
callback cost parameter. A loop over an array literal, a repeated literal or a typed
array of at most 16 elements is a constant loop with its real trip count; any
other iterable is a linear scan of its named size.

## Verification guidance and troubleshooting
A wrong work text names the HIR construct whose model changed. An unknown term
named `unresolved_method_*`, `unregistered_method_*` or
`method_contract_mismatch_*` names the registry check that refused a call.

## Scenarios

### HIR cost model: parameters

#### sizes collection parameters by length, text by bytes, and flags function parameters as callbacks

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize a function with one parameter of each type
   - Expected: seen equals `["arr:length", "sl:length", "dict:length", "txt:bytes", "by_ref:length", "own... (full value in folded executable source)`
   - Expected: res.summary.callback_cost_parameters equals `["cb"])  # oracle: only the function-typed parameter is a callback`
   - Expected: res.summary.function_id equals `"subject")  # oracle: the summary is named after the function`
   - Expected: res.summary.effects_summary_id equals `"hir_effects:pure")  # oracle: the effect region is carried into the effects id`
   - Expected: res.summary.semantic_revision equals `"rev-1")  # oracle: the caller's revision is recorded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Summarize a function with one parameter of each type")
val params = [
    hs_param(1, "arr", hs_arr()),
    hs_param(2, "sl", hs_type(HirTypeKind.Slice(hs_i64()))),
    hs_param(3, "dict", hs_type(HirTypeKind.Dict(hs_i64(), hs_i64()))),
    hs_param(4, "txt", hs_type(HirTypeKind.Str)),
    hs_param(5, "by_ref", hs_type(HirTypeKind.Ref(hs_arr(), false))),
    hs_param(6, "owned", hs_type(HirTypeKind.Isolated(hs_type(HirTypeKind.Str)))),
    hs_param(7, "count", hs_i64()),
    hs_param(8, "cb", hs_type(HirTypeKind.Function([], hs_i64(), [])))
]
val res = hs_run(params, hs_block([]))
var seen: [text] = []
for sp in res.summary.size_parameters:
    seen.push(sp.param_name + ":" + sp.measure.name())
expect(seen).to_equal(["arr:length", "sl:length", "dict:length", "txt:bytes", "by_ref:length", "owned:bytes"])  # oracle: containers are sized by length, text and isolated text by bytes, references see through, and a plain integer has no size
expect(res.summary.callback_cost_parameters).to_equal(["cb"])  # oracle: only the function-typed parameter is a callback
expect(res.summary.function_id).to_equal("subject")  # oracle: the summary is named after the function
expect(res.summary.effects_summary_id).to_equal("hir_effects:pure")  # oracle: the effect region is carried into the effects id
expect(res.summary.semantic_revision).to_equal("rev-1")  # oracle: the caller's revision is recorded
```

</details>

### HIR cost model: control flow

#### models empty blocks, tail values, statements and nested blocks

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize an empty body, a tail value, and each statement kind
   - Expected: hs_work([], hs_block([])) equals `"0")  # oracle: an empty block does no work`
   - Expected: hs_work([], hs_block_tail([], hs_expr(HirExprKind.IntLit(1, None)))) equals `"1")  # oracle: a tail expression is one unmodeled step`
   - Expected: hs_work([], hs_block([let_stmt, assign_stmt])) equals `"2")  # oracle: a let and an assignment each cost the step of their right side`
   - Expected: hs_work([], hs_block([nested, nested])) equals `"2")  # oracle: nested blocks are walked and their steps add`
   - Expected: hs_work([], hs_block([hs_stmt(hs_expr(HirExprKind.IntLit(1, None))), hs_stmt(hs_expr(HirExprKind.IntLit(2, None))), hs_stmt(hs_expr(HirExprKind.IntLit(3, None)))])) equals `"3")  # oracle: statements add in order`
   - Expected: hs_work([], hs_one(hs_expr(HirExprKind.Binary(HirBinOp.Add, hs_expr(HirExprKind.IntLit(1, None)), hs_expr(HirExprKind.IntLit(2, None)))))) equals `"2")  # oracle: a binary expression is its two operands in sequence`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Summarize an empty body, a tail value, and each statement kind")
expect(hs_work([], hs_block([]))).to_equal("0")  # oracle: an empty block does no work
expect(hs_work([], hs_block_tail([], hs_expr(HirExprKind.IntLit(1, None))))).to_equal("1")  # oracle: a tail expression is one unmodeled step
val let_stmt = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 50), hs_i64(), hs_expr(HirExprKind.IntLit(1, None))), span: hs_span(2))
val assign_stmt = HirStmt(kind: HirStmtKind.Assign(hs_named(50, "x"), None, hs_expr(HirExprKind.IntLit(2, None))), span: hs_span(3))
expect(hs_work([], hs_block([let_stmt, assign_stmt]))).to_equal("2")  # oracle: a let and an assignment each cost the step of their right side
val nested = HirStmt(kind: HirStmtKind.Block(hs_block([hs_stmt(hs_expr(HirExprKind.IntLit(1, None)))])), span: hs_span(3))
expect(hs_work([], hs_block([nested, nested]))).to_equal("2")  # oracle: nested blocks are walked and their steps add
expect(hs_work([], hs_block([hs_stmt(hs_expr(HirExprKind.IntLit(1, None))), hs_stmt(hs_expr(HirExprKind.IntLit(2, None))), hs_stmt(hs_expr(HirExprKind.IntLit(3, None)))]))).to_equal("3")  # oracle: statements add in order
expect(hs_work([], hs_one(hs_expr(HirExprKind.Binary(HirBinOp.Add, hs_expr(HirExprKind.IntLit(1, None)), hs_expr(HirExprKind.IntLit(2, None))))))).to_equal("2")  # oracle: a binary expression is its two operands in sequence
```

</details>

#### models if with and without else

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize an if over a scan with an else, and without one
   - Expected: hs_work(params, hs_one(with_else)) equals `"max(items.length, 1) + 2")  # oracle: the condition is evaluated first and c... (full value in folded executable source)`
   - Expected: hs_work(params, hs_one(without_else)) equals `"items.length + 2")  # oracle: the condition step, the branch overhead step, ... (full value in folded executable source)`
   - Expected: hs_work([], hs_one(trivial)) equals `"3")  # oracle: the condition, the one-step then side and the branch overhead`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Summarize an if over a scan with an else, and without one")
val params = [hs_items()]
val scan = hs_call(hs_named(102, "items"), "contains", [hs_unit()], hs_res(OP_LINEAR))
val cond = hs_expr(HirExprKind.BoolLit(true))
val with_else = hs_expr(HirExprKind.If(cond, hs_one(scan), Some(hs_one(hs_expr(HirExprKind.IntLit(1, None))))))
expect(hs_work(params, hs_one(with_else))).to_equal("max(items.length, 1) + 2")  # oracle: the condition is evaluated first and costs one step, the if itself one more, and neither side dominates symbolically, so the maximum stays
val without_else = hs_expr(HirExprKind.If(cond, hs_one(scan), None))
expect(hs_work(params, hs_one(without_else))).to_equal("items.length + 2")  # oracle: the condition step, the branch overhead step, and the scan side that a missing else cannot beat
val trivial = hs_expr(HirExprKind.If(cond, hs_one(hs_expr(HirExprKind.IntLit(2, None))), None))
expect(hs_work([], hs_one(trivial))).to_equal("3")  # oracle: the condition, the one-step then side and the branch overhead
```

</details>

<details>
<summary>Advanced: models for, while and loop</summary>

#### models for, while and loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Loop over a named array parameter, an unnamed variable, a known and an unknown symbol
   - Expected: hs_work(params, hs_one(hs_for(hs_named(102, "items"), body))) equals `"items.length")  # oracle: a loop over a named collection costs its length ti... (full value in folded executable source)`
   - Expected: hs_work(params, hs_one(hs_for(hs_var(102), body))) equals `"items.length")  # oracle: a bare variable that is a parameter is named by th... (full value in folded executable source)`
   - Expected: hs_work(params, hs_one(hs_for(hs_var(999), body))) equals `"sym_999.length")  # oracle: a bare variable with no known name is named by i... (full value in folded executable source)`
- Loop over a short literal, over a repeated array and over a typed fixed-size array
   - Expected: hs_work([], hs_one(hs_for(three, body))) equals `"3")  # oracle: a literal with three elements is a three-trip constant loop`
   - Expected: hs_work([], hs_one(hs_for(repeated, body))) equals `"10")  # oracle: a literal repeated ten times runs the unit body ten times`
   - Expected: hs_work([], hs_one(hs_for(typed, body))) equals `"4")  # oracle: a typed array of size four runs the unit body four times`
- Loop with while and with an unconditional loop
   - Expected: while_res.summary.unresolved_terms equals `["unbounded_while_condition"])  # oracle: a while loop has no modeled bound`
   - Expected: loop_res.summary.unresolved_terms equals `["unbounded_loop_expr"])  # oracle: an unconditional loop has no modeled bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Loop over a named array parameter, an unnamed variable, a known and an unknown symbol")
val params = [hs_items()]
val body = hs_block([hs_stmt(hs_expr(HirExprKind.IntLit(1, None)))])
expect(hs_work(params, hs_one(hs_for(hs_named(102, "items"), body)))).to_equal("items.length")  # oracle: a loop over a named collection costs its length times the body
expect(hs_work(params, hs_one(hs_for(hs_var(102), body)))).to_equal("items.length")  # oracle: a bare variable that is a parameter is named by the parameter
expect(hs_work(params, hs_one(hs_for(hs_var(999), body)))).to_equal("sym_999.length")  # oracle: a bare variable with no known name is named by its symbol id
val unmodeled = hs_work(params, hs_one(hs_for(hs_call(hs_unit(), "stream", [], MethodResolution.Unresolved), body)))
expect(unmodeled).to_contain("unmodeled_collection_expr")  # oracle: an iterable that is not a variable has an unknown size
step("Loop over a short literal, over a repeated array and over a typed fixed-size array")
val three = hs_expr(HirExprKind.ArrayLit([hs_unit(), hs_unit(), hs_unit()], None))
expect(hs_work([], hs_one(hs_for(three, body)))).to_equal("3")  # oracle: a literal with three elements is a three-trip constant loop
val repeated = hs_expr(HirExprKind.ArrayRepeat(hs_unit(), hs_expr(HirExprKind.IntLit(10, None)), None))
expect(hs_work([], hs_one(hs_for(repeated, body)))).to_equal("10")  # oracle: a literal repeated ten times runs the unit body ten times
val fixed_type = HirType(kind: HirTypeKind.Array(hs_i64(), Some(4)), span: hs_span(1))
val typed = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 60), "quad"), has_type_: true, type_: fixed_type, span: hs_span(3))
expect(hs_work([], hs_one(hs_for(typed, body)))).to_equal("4")  # oracle: a typed array of size four runs the unit body four times
step("Loop with while and with an unconditional loop")
val while_res = hs_run([], hs_one(hs_expr(HirExprKind.While(hs_expr(HirExprKind.BoolLit(true)), body, None))))
expect(while_res.summary.unresolved_terms).to_equal(["unbounded_while_condition"])  # oracle: a while loop has no modeled bound
val loop_res = hs_run([], hs_one(hs_expr(HirExprKind.Loop(body, None))))
expect(loop_res.summary.unresolved_terms).to_equal(["unbounded_loop_expr"])  # oracle: an unconditional loop has no modeled bound
```

</details>


</details>

### HIR cost model: collection method calls

#### uses the registry cost of a resolved, registered, matching method

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call one method of each cost class on the array parameter
   - Expected: hs_work(params, hs_one(hs_call(items, "len", [], hs_res(OP_CONST)))) equals `"1")  # oracle: a constant-cost method is one step`
   - Expected: hs_work(params, hs_one(hs_call(items, "push", [arg], hs_res(OP_AMORT)))) equals `"1")  # oracle: an amortized constant method is one step`
   - Expected: hs_work(params, hs_one(hs_call(items, "get", [arg], hs_res(OP_EXPECTED)))) equals `"1")  # oracle: an expected-constant method is one step`
   - Expected: hs_work(params, hs_one(hs_call(items, "contains", [arg], hs_res(OP_LINEAR)))) equals `"items.length")  # oracle: a linear method scans its receiver once`
   - Expected: hs_work(params, hs_one(hs_call(items, "sort", [], hs_res(OP_NLOGN)))) equals `"items.length*log(items.length)")  # oracle: a sort costs n log n`
   - Expected: mystery.summary.unresolved_terms equals `["cost_not_modeled"])  # oracle: a registered method with an unknown cost cla... (full value in folded executable source)`
- Call a linear method inside a loop over the same parameter
   - Expected: hs_work(params, nested) equals `"items.length*items.length")  # oracle: a scan inside a traversal multiplies`
   - Expected: hs_run(params, nested).findings[0].rule_code equals `"PERF-COST-001")  # oracle: and is reported as a repeated scan`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call one method of each cost class on the array parameter")
val params = [hs_items()]
val items = hs_named(102, "items")
val arg = hs_expr(HirExprKind.IntLit(1, None))
expect(hs_work(params, hs_one(hs_call(items, "len", [], hs_res(OP_CONST))))).to_equal("1")  # oracle: a constant-cost method is one step
expect(hs_work(params, hs_one(hs_call(items, "push", [arg], hs_res(OP_AMORT))))).to_equal("1")  # oracle: an amortized constant method is one step
expect(hs_work(params, hs_one(hs_call(items, "get", [arg], hs_res(OP_EXPECTED))))).to_equal("1")  # oracle: an expected-constant method is one step
expect(hs_work(params, hs_one(hs_call(items, "contains", [arg], hs_res(OP_LINEAR))))).to_equal("items.length")  # oracle: a linear method scans its receiver once
expect(hs_work(params, hs_one(hs_call(items, "sort", [], hs_res(OP_NLOGN))))).to_equal("items.length*log(items.length)")  # oracle: a sort costs n log n
val mystery = hs_run(params, hs_one(hs_call(items, "mystery", [], hs_res(OP_UNKNOWN))))
expect(mystery.summary.unresolved_terms).to_equal(["cost_not_modeled"])  # oracle: a registered method with an unknown cost class carries the registry's reason
step("Call a linear method inside a loop over the same parameter")
val nested = hs_one(hs_for(items, hs_one(hs_call(items, "contains", [arg], hs_res(OP_LINEAR)))))
expect(hs_work(params, nested)).to_equal("items.length*items.length")  # oracle: a scan inside a traversal multiplies
expect(hs_run(params, nested).findings[0].rule_code).to_equal("PERF-COST-001")  # oracle: and is reported as a repeated scan
```

</details>

#### refuses methods that are unresolved, unregistered, mismatched or backed by an invalid registry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call methods that fail each registry check
   - Expected: unresolved.summary.unresolved_terms equals `["unresolved_method_frobnicate"])  # oracle: a method with no resolved symbol... (full value in folded executable source)`
   - Expected: unregistered.summary.unresolved_terms equals `["unregistered_method_frobnicate"])  # oracle: a resolved symbol the registry... (full value in folded executable source)`
   - Expected: wrong_args.summary.unresolved_terms equals `["method_contract_mismatch_contains"])  # oracle: the registered contract tak... (full value in folded executable source)`
   - Expected: wrong_receiver.summary.unresolved_terms equals `["method_contract_mismatch_contains"])  # oracle: the registered receiver is ... (full value in folded executable source)`
   - Expected: invalid.summary.unresolved_terms equals `["unresolved_method_frobnicate"])  # oracle: an invalid registry admits no op... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call methods that fail each registry check")
val params = [hs_items()]
val items = hs_named(102, "items")
val arg = hs_expr(HirExprKind.IntLit(1, None))
val unresolved = hs_run(params, hs_one(hs_call(items, "frobnicate", [arg], MethodResolution.Unresolved)))
expect(unresolved.summary.unresolved_terms).to_equal(["unresolved_method_frobnicate"])  # oracle: a method with no resolved symbol is not trusted by its name
val unregistered = hs_run(params, hs_one(hs_call(items, "frobnicate", [arg], hs_res(999))))
expect(unregistered.summary.unresolved_terms).to_equal(["unregistered_method_frobnicate"])  # oracle: a resolved symbol the registry does not know is refused
val wrong_args = hs_run(params, hs_one(hs_call(items, "contains", [], hs_res(OP_LINEAR))))
expect(wrong_args.summary.unresolved_terms).to_equal(["method_contract_mismatch_contains"])  # oracle: the registered contract takes one argument, the call has none
val int_receiver = HirExpr(kind: HirExprKind.IntLit(1, None), has_type_: true, type_: hs_i64(), span: hs_span(3))
val wrong_receiver = hs_run(params, hs_one(hs_call(int_receiver, "contains", [arg], hs_res(OP_LINEAR))))
expect(wrong_receiver.summary.unresolved_terms).to_equal(["method_contract_mismatch_contains"])  # oracle: the registered receiver is an array and the call's receiver is a literal of another kind
var broken = hs_registry()
broken.register(hs_summary(-3, "Array.bad", HirPerfCostClass.Constant, 0))
val invalid = summarize_hir_function_v1(hs_fn(params, hs_one(hs_call(items, "frobnicate", [arg], hs_res(OP_LINEAR)))), "src/spec.spl", "rev-1", broken, {}, default_perf_summarizer_config_v1())
expect(invalid.summary.unresolved_terms).to_equal(["unresolved_method_frobnicate"])  # oracle: an invalid registry admits no operation at all
```

</details>

#### falls back to a conservative cost for well-known collection methods the registry cannot vouch for

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call well-known methods through an unresolved call and through an unregistered symbol
   - Expected: hs_work(params, hs_one(hs_call(items, "find", [arg], MethodResolution.Unresolved))) equals `"items.length")  # oracle: an unresolved find on an array is bounded by one s... (full value in folded executable source)`
   - Expected: hs_work(params, hs_one(hs_call(items, "contains", [arg], hs_res(999)))) equals `"items.length")  # oracle: an unregistered contains gets the same conservativ... (full value in folded executable source)`
   - Expected: hs_work(params, hs_one(hs_call(items, "len", [], MethodResolution.Unresolved))) equals `"1")  # oracle: len is one step`
   - Expected: hs_run(params, hs_one(hs_call(items, "find", [arg], MethodResolution.Unresolved))).summary.unresolved_terms equals `[])  # oracle: a fallback is not an unresolved term`
   - Expected: hs_work(params, hs_one(hs_call(dict_recv, "get", [arg], MethodResolution.Unresolved))) equals `"1")  # oracle: a dict lookup is one step`
   - Expected: hs_run(params, hs_one(hs_call(dict_recv, "frobnicate", [arg], MethodResolution.Unresolved))).summary.unresolved_terms equals `["unresolved_method_frobnicate"])  # oracle: a method the fallback table does... (full value in folded executable source)`
   - Expected: hs_run(params, hs_one(hs_call(text_recv, "find", [arg], MethodResolution.Unresolved))).summary.unresolved_terms equals `["unresolved_method_find"])  # oracle: the fallback only covers arrays, slice... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Call well-known methods through an unresolved call and through an unregistered symbol")
val params = [hs_items()]
val items = hs_named(102, "items")
val arg = hs_expr(HirExprKind.IntLit(1, None))
expect(hs_work(params, hs_one(hs_call(items, "find", [arg], MethodResolution.Unresolved)))).to_equal("items.length")  # oracle: an unresolved find on an array is bounded by one scan of the receiver
expect(hs_work(params, hs_one(hs_call(items, "contains", [arg], hs_res(999))))).to_equal("items.length")  # oracle: an unregistered contains gets the same conservative scan
expect(hs_work(params, hs_one(hs_call(items, "len", [], MethodResolution.Unresolved)))).to_equal("1")  # oracle: len is one step
expect(hs_run(params, hs_one(hs_call(items, "find", [arg], MethodResolution.Unresolved))).summary.unresolved_terms).to_equal([])  # oracle: a fallback is not an unresolved term
val dict_type = hs_type(HirTypeKind.Dict(hs_i64(), hs_i64()))
val dict_recv = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 102), "items"), has_type_: true, type_: dict_type, span: hs_span(3))
expect(hs_work(params, hs_one(hs_call(dict_recv, "get", [arg], MethodResolution.Unresolved)))).to_equal("1")  # oracle: a dict lookup is one step
expect(hs_run(params, hs_one(hs_call(dict_recv, "frobnicate", [arg], MethodResolution.Unresolved))).summary.unresolved_terms).to_equal(["unresolved_method_frobnicate"])  # oracle: a method the fallback table does not list stays unresolved
val text_recv = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 102), "items"), has_type_: true, type_: hs_type(HirTypeKind.Str), span: hs_span(3))
expect(hs_run(params, hs_one(hs_call(text_recv, "find", [arg], MethodResolution.Unresolved))).summary.unresolved_terms).to_equal(["unresolved_method_find"])  # oracle: the fallback only covers arrays, slices and dicts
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

- `REQ-012`
- `REQ-019`
- `REQ-016`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9cc650caf773bbcdc97df4d5d1e24dc751d2d2234cfa833676d319bff81a0f90`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9cc650caf773bbcdc97df4d5d1e24dc751d2d2234cfa833676d319bff81a0f90`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9cc650caf773bbcdc97df4d5d1e24dc751d2d2234cfa833676d319bff81a0f90`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/perf_cost_summary_hir_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/perf_cost_summary_hir_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
