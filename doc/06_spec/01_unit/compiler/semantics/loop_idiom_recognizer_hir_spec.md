# loop_idiom_recognizer_hir_spec

> Executable specification of the typed-HIR half of the loop-idiom recognizer in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# loop_idiom_recognizer_hir_spec

Executable specification of the typed-HIR half of the loop-idiom recognizer in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/loop_idiom_recognizer_hir_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the typed-HIR half of the loop-idiom recognizer in
`src/compiler/35.semantics/perf/loop_idiom_recognizer_v1.spl`. One bounded
bottom-up pass over a function body summarizes every expression and statement,
then matches adjacent statements against the six conservative loop families
(map, filter, filter-map, ordered fold, any/all search, find). The pass records
the hazards the safety verifier needs: break or continue, throw or try,
await or yield, and whether the body reads the builder it is filling.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint pipeline
that feeds the recognizer typed HIR.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/loop_idiom_recognizer_hir_spec.spl`.
Scenarios build `HirFunction` values by hand with an `Array.append` registry
fixture. Previews are the observable surface: every expression kind has one
rendering, so a wrong preview names the expression kind that regressed.

## Compatibility and limitations
The source-tree half of the recognizer is specified in
`loop_idiom_recognizer_source_spec.spl`. The recognizer never mutates HIR. It
renders at most 192 levels of nesting and keeps at most 32 distinct symbol
references per node, which is a documented bound of the single-pass design.

## Verification guidance and troubleshooting
A missing candidate usually means the loop body was not a single statement, had
a label, or its append had no admitted symbol. A wrong preview names the
expression kind in the table of the first scenario.

## Scenarios

### HIR loop recognizer: expression rendering

#### renders every expression kind the walk understands into a stable preview

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append one expression of each kind inside a map loop and read the transform preview
   - Expected: lh_map_preview(pair.0) equals `pair.1)  # oracle: each expression kind has exactly one rendering; unknown ki... (full value in folded executable source)`
- Render each binary operator
   - Expected: lh_map_preview(lh_expr(HirExprKind.Binary(pair.0, item, lh_int(2)))) equals `"item " + pair.1 + " 2")  # oracle: the operator symbol is the surface syntax... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-017
step("Append one expression of each kind inside a map loop and read the transform preview")
val item = lh_named(12, "item")
val cases: [(HirExpr, text)] = [
    (lh_int(7), "7"),
    (lh_bool(true), "true"),
    (lh_bool(false), "false"),
    (lh_expr(HirExprKind.StringLit("a", None)), "\"a\""),
    (lh_unit(), "()"),
    (lh_expr(HirExprKind.Var(SymbolId(id: 77))), "v77"),
    (item, "item"),
    (lh_expr(HirExprKind.Field(item, "id", None)), "item.id"),
    (lh_expr(HirExprKind.ArrayLit([lh_int(1), lh_int(2)], None)), "[1, 2]"),
    (lh_expr(HirExprKind.ArrayLit([], None)), "[]"),
    (lh_expr(HirExprKind.Unary(HirUnaryOp.Not, item)), "not (item)"),
    (lh_expr(HirExprKind.Unary(HirUnaryOp.Neg, item)), "-item"),
    (lh_expr(HirExprKind.Call(lh_named(80, "f"), [lh_arg(item), lh_arg(lh_int(2))], [])), "f(item, 2)"),
    (lh_expr(HirExprKind.MethodCall(item, "scale", [lh_arg(lh_int(3))], MethodResolution.Unresolved)), "item.scale(3)"),
    (lh_expr(HirExprKind.Block(lh_block_tail([], lh_int(5)))), "5"),
    (lh_expr(HirExprKind.FloatLit(1.5, None)), "expr")
]
for pair in cases:
    expect(lh_map_preview(pair.0)).to_equal(pair.1)  # oracle: each expression kind has exactly one rendering; unknown kinds render as the word expr
step("Render each binary operator")
val ops: [(HirBinOp, text)] = [
    (HirBinOp.Add, "+"), (HirBinOp.Sub, "-"), (HirBinOp.Mul, "*"), (HirBinOp.Div, "/"),
    (HirBinOp.Mod, "%"), (HirBinOp.Eq, "=="), (HirBinOp.NotEq, "!="), (HirBinOp.Lt, "<"),
    (HirBinOp.LtEq, "<="), (HirBinOp.Gt, ">"), (HirBinOp.GtEq, ">="), (HirBinOp.And, "and"),
    (HirBinOp.Or, "or"), (HirBinOp.Concat, "++"), (HirBinOp.Pow, "op")
]
for pair in ops:
    expect(lh_map_preview(lh_expr(HirExprKind.Binary(pair.0, item, lh_int(2))))).to_equal("item " + pair.1 + " 2")  # oracle: the operator symbol is the surface syntax; operators without a symbol render as op
```

</details>

#### renders control transfers and suspension points and records them as hazards

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append each control transfer as the appended value and read the idiom hazard flags
   - Expected: idiom.transform_preview equals `Some(row.1))  # oracle: a transfer renders as its keyword, with the operand w... (full value in folded executable source)`
   - Expected: idiom.has_break_or_continue equals `row.2)  # oracle: only break and continue set the exit flag`
   - Expected: idiom.has_throw_or_try equals `row.3)  # oracle: only throw and try set the failure flag`
   - Expected: idiom.has_await_or_yield equals `row.4)  # oracle: only await and yield set the suspension flag`
- Append a plain value and read the clean flags
   - Expected: clean.has_break_or_continue or clean.has_throw_or_try or clean.has_await_or_yield is false
   - Expected: clean.has_inner_return is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Append each control transfer as the appended value and read the idiom hazard flags")
val item = lh_named(12, "item")
val transfers: [(HirExpr, text, bool, bool, bool)] = [
    (lh_expr(HirExprKind.Try(item)), "item?", false, true, false),
    (lh_expr(HirExprKind.Throw(item)), "throw item", false, true, false),
    (lh_expr(HirExprKind.Await(item)), "await item", false, false, true),
    (lh_expr(HirExprKind.Yield(Some(item))), "yield", false, false, true),
    (lh_expr(HirExprKind.Yield(None)), "yield", false, false, true),
    (lh_expr(HirExprKind.Break("", Some(item))), "break", true, false, false),
    (lh_expr(HirExprKind.Break("", None)), "break", true, false, false),
    (lh_expr(HirExprKind.Continue(None)), "continue", true, false, false),
    (lh_expr(HirExprKind.Return(Some(item))), "return item", false, false, false),
    (lh_expr(HirExprKind.Return(None)), "return", false, false, false),
    (lh_expr(HirExprKind.Binary(HirBinOp.Add, lh_expr(HirExprKind.Break("", None)), item)), "break + item", true, false, false)
]
for row in transfers:
    val idiom = lh_map_report(row.0).raw_idioms[0]
    expect(idiom.transform_preview).to_equal(Some(row.1))  # oracle: a transfer renders as its keyword, with the operand where one is printed
    expect(idiom.has_break_or_continue).to_equal(row.2)  # oracle: only break and continue set the exit flag
    expect(idiom.has_throw_or_try).to_equal(row.3)  # oracle: only throw and try set the failure flag
    expect(idiom.has_await_or_yield).to_equal(row.4)  # oracle: only await and yield set the suspension flag
step("Append a plain value and read the clean flags")
val clean = lh_map_report(item).raw_idioms[0]
expect(clean.has_break_or_continue or clean.has_throw_or_try or clean.has_await_or_yield).to_equal(false)  # oracle: an ordinary append carries no hazard
expect(clean.has_inner_return).to_equal(false)  # oracle: a builder loop has no inner return
```

</details>

#### bounds nesting depth and the number of tracked references

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append a field access nested 200 levels deep
- Append an array literal that mentions 40 distinct variables, one of them twice
   - Expected: wide.candidates.len() equals `1)  # oracle: a wide expression is still recognized; only the tracked referen... (full value in folded executable source)`
   - Expected: wide.nodes_visited equals `53)  # oracle: 41 elements plus the array literal, append call and receiver, ... (full value in folded executable source)`
- Reference the builder only after 33 other distinct variables, in the appended value and in a predicate
   - Expected: overflow_map.body_references_target_binding is true
   - Expected: overflow_filter.body_references_target_binding is true
   - Expected: overflow_transform.body_references_target_binding is true
   - Expected: crowded_without_builder.body_references_target_binding is true
   - Expected: small.body_references_target_binding is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-023
step("Append a field access nested 200 levels deep")
var deep = lh_named(12, "item")
var level = 0
while level < 200:
    deep = lh_expr(HirExprKind.Field(deep, "f", None))
    level = level + 1
val deep_preview = lh_map_preview(deep)
expect(deep_preview).to_start_with("....f.f")  # oracle: below depth 192 the walk renders three dots instead of descending, then the field names follow
step("Append an array literal that mentions 40 distinct variables, one of them twice")
var elements: [HirExpr] = []
var n = 0
while n < 40:
    elements.push(lh_expr(HirExprKind.Var(SymbolId(id: 100 + n))))
    n = n + 1
elements.push(lh_expr(HirExprKind.Var(SymbolId(id: 100))))
val wide = lh_map_report(lh_expr(HirExprKind.ArrayLit(elements, None)))
expect(wide.candidates.len()).to_equal(1)  # oracle: a wide expression is still recognized; only the tracked reference list is capped at 32
expect(wide.raw_idioms[0].transform_preview.unwrap()).to_start_with("[v100, v101, v102")  # oracle: elements render in source order
expect(wide.nodes_visited).to_equal(53)  # oracle: 41 elements plus the array literal, append call and receiver, loop, iterator, body block and statement, let and its initializer, and the function block and tail make 53
step("Reference the builder only after 33 other distinct variables, in the appended value and in a predicate")
var crowd: [HirExpr] = []
var c = 0
while c < 33:
    crowd.push(lh_expr(HirExprKind.Var(SymbolId(id: 200 + c))))
    c = c + 1
var with_builder = crowd
with_builder.push(lh_named_arr(13, "result"))
val overflow_map = lh_map_report(lh_expr(HirExprKind.ArrayLit(with_builder, None))).raw_idioms[0]
expect(overflow_map.body_references_target_binding).to_equal(true)  # oracle: once the 32-reference cap is exceeded the list can no longer rule the builder out, so the recognizer must assume it is read (fail closed)
val crowd_pred = lh_expr(HirExprKind.ArrayLit(with_builder, None))
val overflow_filter = lh_run(lh_builder_body(lh_block([lh_if_stmt(crowd_pred, [lh_append(lh_named_arr(13, "result"), [lh_arg(lh_named(12, "x"))], lh_appended())])]))).raw_idioms[0]
expect(overflow_filter.body_references_target_binding).to_equal(true)  # oracle: the same overflow rule applies to the predicate's references
val overflow_transform = lh_run(lh_builder_body(lh_block([lh_if_stmt(lh_bool(true), [lh_append(lh_named_arr(13, "result"), [lh_arg(lh_expr(HirExprKind.ArrayLit(with_builder, None)))], lh_appended())])]))).raw_idioms[0]
expect(overflow_transform.body_references_target_binding).to_equal(true)  # oracle: and to the appended value of a filter-map
val crowded_without_builder = lh_map_report(lh_expr(HirExprKind.ArrayLit(crowd, None))).raw_idioms[0]
expect(crowded_without_builder.body_references_target_binding).to_equal(true)  # oracle: 33 distinct references already overflow the cap, so even a body that never mentions the builder is treated as possibly reading it
val small = lh_map_report(lh_expr(HirExprKind.ArrayLit([lh_expr(HirExprKind.Var(SymbolId(id: 200)))], None))).raw_idioms[0]
expect(small.body_references_target_binding).to_equal(false)  # oracle: below the cap the exact reference list is used, and it does not contain the builder
```

</details>

### HIR loop recognizer: builder loops

#### recognizes map, filter and filter-map builders and reports the builder and induction names

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Recognize a map whose appended value is an expression over the induction variable
   - Expected: mapped.family equals `LoopIdiomFamily.Map)  # oracle: an empty array filled by one append per eleme... (full value in folded executable source)`
   - Expected: mapped.target_binding equals `"result")  # oracle: the builder is named by its last visible name`
   - Expected: mapped.induction_var equals `"x")  # oracle: the induction variable is named by the body occurrence`
   - Expected: mapped.iterator_source_expr equals `"items")  # oracle: the parameter name is resolved from the function signature`
   - Expected: mapped.replacement_preview equals `"result = items.iter().map(x -> x * 2).collect()")  # oracle: template source... (full value in folded executable source)`
   - Expected: mapped.expected_old_text equals `"result = []\nfor x in items")  # oracle: the old text is the let line and th... (full value in folded executable source)`
   - Expected: mapped.region_id equals `"hir-loop-1")  # oracle: regions are numbered from one in discovery order`
   - Expected: mapped.body_references_target_binding is false
   - Expected: mapped.source_aliases_target_binding is false
   - Expected: mapped.source_span.line equals `1)  # oracle: the span starts at the let and ends at the loop, so its start l... (full value in folded executable source)`
- Recognize a filter and a filter-map under an if
   - Expected: filter.family equals `LoopIdiomFamily.Filter)  # oracle: appending the induction variable itself un... (full value in folded executable source)`
   - Expected: filter.replacement_preview equals `"result = items.iter().filter(x -> x > 0).collect()")  # oracle: filter has n... (full value in folded executable source)`
   - Expected: filter.transform_preview.? is false
   - Expected: fm.family equals `LoopIdiomFamily.FilterMap)  # oracle: appending a different value under an if... (full value in folded executable source)`
   - Expected: fm.replacement_preview equals `"result = items.iter().filter(x -> x > 0).map(x -> x * 2).collect()")  # orac... (full value in folded executable source)`
- Read the builder inside the predicate and iterate the builder itself
   - Expected: self_ref.body_references_target_binding is true
   - Expected: lh_run(alias_body).raw_idioms[0].source_aliases_target_binding is true
   - Expected: map_ref.body_references_target_binding is true
   - Expected: reads_in_transform.body_references_target_binding is true
   - Expected: named_arg.transform_preview equals `Some(""))  # oracle: a named first argument is not the positional element, so... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Recognize a map whose appended value is an expression over the induction variable")
val item = lh_named(12, "x")
val mapped = lh_map_report(lh_expr(HirExprKind.Binary(HirBinOp.Mul, item, lh_int(2)))).raw_idioms[0]
expect(mapped.family).to_equal(LoopIdiomFamily.Map)  # oracle: an empty array filled by one append per element is a map
expect(mapped.target_binding).to_equal("result")  # oracle: the builder is named by its last visible name
expect(mapped.induction_var).to_equal("x")  # oracle: the induction variable is named by the body occurrence
expect(mapped.iterator_source_expr).to_equal("items")  # oracle: the parameter name is resolved from the function signature
expect(mapped.replacement_preview).to_equal("result = items.iter().map(x -> x * 2).collect()")  # oracle: template source.iter().map(var -> transform).collect()
expect(mapped.expected_old_text).to_equal("result = []\nfor x in items")  # oracle: the old text is the let line and the loop header
expect(mapped.region_id).to_equal("hir-loop-1")  # oracle: regions are numbered from one in discovery order
expect(mapped.body_references_target_binding).to_equal(false)  # oracle: x * 2 does not read the builder
expect(mapped.source_aliases_target_binding).to_equal(false)  # oracle: the builder is not the iterated parameter
expect(mapped.source_span.line).to_equal(1)  # oracle: the span starts at the let and ends at the loop, so its start line is the let line
step("Recognize a filter and a filter-map under an if")
val pred = lh_expr(HirExprKind.Binary(HirBinOp.Gt, item, lh_int(0)))
val filter_body = lh_builder_body(lh_block([lh_if_stmt(pred, [lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())])]))
val filter = lh_run(filter_body).raw_idioms[0]
expect(filter.family).to_equal(LoopIdiomFamily.Filter)  # oracle: appending the induction variable itself under an if is a filter
expect(filter.replacement_preview).to_equal("result = items.iter().filter(x -> x > 0).collect()")  # oracle: filter has no map stage
expect(filter.transform_preview.?).to_equal(false)  # oracle: a filter carries no transform
val doubled = lh_expr(HirExprKind.Binary(HirBinOp.Mul, item, lh_int(2)))
val fm_body = lh_builder_body(lh_block([lh_if_stmt(pred, [lh_append(lh_named_arr(13, "result"), [lh_arg(doubled)], lh_appended())])]))
val fm = lh_run(fm_body).raw_idioms[0]
expect(fm.family).to_equal(LoopIdiomFamily.FilterMap)  # oracle: appending a different value under an if is a filter-map
expect(fm.replacement_preview).to_equal("result = items.iter().filter(x -> x > 0).map(x -> x * 2).collect()")  # oracle: filter first, then map
step("Read the builder inside the predicate and iterate the builder itself")
val reads_builder = lh_expr(HirExprKind.Binary(HirBinOp.Gt, item, lh_expr(HirExprKind.MethodCall(lh_named_arr(13, "result"), "len", [], MethodResolution.Unresolved))))
val self_ref = lh_run(lh_builder_body(lh_block([lh_if_stmt(reads_builder, [lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())])]))).raw_idioms[0]
expect(self_ref.body_references_target_binding).to_equal(true)  # oracle: the predicate reads the builder, so partial output is observable
val alias_body = lh_block_tail([lh_let(14, lh_empty_array()), lh_for(lh_block([lh_append(lh_named_arr(14, "items"), [lh_arg(item)], lh_appended())]), None)], lh_named_arr(14, "items"))
expect(lh_run(alias_body).raw_idioms[0].source_aliases_target_binding).to_equal(true)  # oracle: the loop iterates the same symbol it appends to
val map_ref = lh_map_report(lh_expr(HirExprKind.MethodCall(lh_named_arr(13, "result"), "len", [], MethodResolution.Unresolved))).raw_idioms[0]
expect(map_ref.body_references_target_binding).to_equal(true)  # oracle: the appended value reads the builder
val reads_in_transform = lh_run(lh_builder_body(lh_block([lh_if_stmt(pred, [lh_append(lh_named_arr(13, "result"), [lh_arg(lh_expr(HirExprKind.MethodCall(lh_named_arr(13, "result"), "len", [], MethodResolution.Unresolved)))], lh_appended())])]))).raw_idioms[0]
expect(reads_in_transform.body_references_target_binding).to_equal(true)  # oracle: the appended value reads the builder even though the predicate does not
val unnamed_arg = HirCallArg(has_name: true, name: "item", value: item, span: lh_span(3))
val named_arg = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [unnamed_arg], lh_appended())]))).raw_idioms[0]
expect(named_arg.transform_preview).to_equal(Some(""))  # oracle: a named first argument is not the positional element, so the transform is empty
```

</details>

<details>
<summary>Advanced: refuses builder loops whose append is not admitted or not shaped like one element per iteration</summary>

#### refuses builder loops whose append is not admitted or not shaped like one element per iteration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append through an unresolved method, an unregistered symbol and a non-append registry entry
   - Expected: unresolved.candidates.len() equals `0)  # oracle: S13 without a resolved symbol the spelling append proves nothing`
   - Expected: cond_unresolved.rejected_reasons.len() equals `1)  # oracle: the filter shape refuses an unresolved append the same way`
- Append two arguments, and none
   - Expected: two.candidates.len() equals `0)  # oracle: the registry admits append with exactly one argument`
   - Expected: zero.candidates.len() equals `0)  # oracle: an append with no argument is not one element per iteration`
   - Expected: cond_two.candidates.len() equals `0)  # oracle: the filter shape has the same one-argument rule`
- Append to another variable, start from a non-empty array, or use a loop the matcher does not model
   - Expected: other.candidates.len() equals `0)  # oracle: the loop does not fill the declared builder`
   - Expected: seeded.candidates.len() equals `0)  # oracle: a builder with initial content is not a fresh collect`
   - Expected: labeled.candidates.len() equals `0)  # oracle: a labeled loop can be a break target, so it is not summarized a... (full value in folded executable source)`
   - Expected: two_stmts.candidates.len() equals `0)  # oracle: only a single-statement body is matched`
   - Expected: with_tail.candidates.len() equals `0)  # oracle: a body that yields a value is not a plain statement loop`
- Append conditionally to another variable, conditionally to a seeded array, and assign conditionally to another variable
   - Expected: cond_other.candidates.len() equals `0)  # oracle: the guarded append fills a different array than the declared bu... (full value in folded executable source)`
   - Expected: cond_seeded.candidates.len() equals `0)  # oracle: a guarded append onto an array with initial content is not a fr... (full value in folded executable source)`
   - Expected: cond_assign_other.candidates.len() equals `0)  # oracle: a guarded assignment to another variable is not the declared ac... (full value in folded executable source)`
- Use a loop that is not adjacent to the let
   - Expected: separated.candidates.len() equals `0)  # oracle: only a let immediately followed by its loop is recognized`
   - Expected: trailing_let.candidates.len() equals `0)  # oracle: a let at the end of the block has no loop to pair with`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Append through an unresolved method, an unregistered symbol and a non-append registry entry")
val item = lh_named(12, "x")
val unresolved = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], MethodResolution.Unresolved)])))
expect(unresolved.candidates.len()).to_equal(0)  # oracle: S13 without a resolved symbol the spelling append proves nothing
expect(unresolved.rejected_reasons[0]).to_contain("lacks a resolved SymbolId")  # oracle: the reason names the missing symbol
val unregistered = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 999)))])))
expect(unregistered.rejected_reasons[0]).to_contain("SymbolId 999")  # oracle: a user append has another symbol id
val cond_unresolved = lh_run(lh_builder_body(lh_block([lh_if_stmt(lh_bool(true), [lh_append(lh_named_arr(13, "result"), [lh_arg(item)], MethodResolution.Unresolved)])])))
expect(cond_unresolved.rejected_reasons.len()).to_equal(1)  # oracle: the filter shape refuses an unresolved append the same way
step("Append two arguments, and none")
val two = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item), lh_arg(item)], lh_appended())])))
expect(two.candidates.len()).to_equal(0)  # oracle: the registry admits append with exactly one argument
val zero = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [], lh_appended())])))
expect(zero.candidates.len()).to_equal(0)  # oracle: an append with no argument is not one element per iteration
val cond_two = lh_run(lh_builder_body(lh_block([lh_if_stmt(lh_bool(true), [lh_append(lh_named_arr(13, "result"), [lh_arg(item), lh_arg(item)], lh_appended())])])))
expect(cond_two.candidates.len()).to_equal(0)  # oracle: the filter shape has the same one-argument rule
step("Append to another variable, start from a non-empty array, or use a loop the matcher does not model")
val other = lh_run(lh_block_tail([lh_let(13, lh_empty_array()), lh_for(lh_block([lh_append(lh_named_arr(99, "other"), [lh_arg(item)], lh_appended())]), None)], lh_named_arr(13, "result")))
expect(other.candidates.len()).to_equal(0)  # oracle: the loop does not fill the declared builder
val seeded = lh_run(lh_block_tail([lh_let(13, lh_arr_expr(HirExprKind.ArrayLit([lh_int(1)], None))), lh_for(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())]), None)], lh_named_arr(13, "result")))
expect(seeded.candidates.len()).to_equal(0)  # oracle: a builder with initial content is not a fresh collect
val labeled = lh_run(lh_builder_body_with_label(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())])))
expect(labeled.candidates.len()).to_equal(0)  # oracle: a labeled loop can be a break target, so it is not summarized as a plain loop
val two_stmts = lh_run(lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended()), lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())])))
expect(two_stmts.candidates.len()).to_equal(0)  # oracle: only a single-statement body is matched
val with_tail = lh_run(lh_builder_body(lh_block_tail([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())], item)))
expect(with_tail.candidates.len()).to_equal(0)  # oracle: a body that yields a value is not a plain statement loop
step("Append conditionally to another variable, conditionally to a seeded array, and assign conditionally to another variable")
val cond_pred = lh_expr(HirExprKind.Binary(HirBinOp.Gt, item, lh_int(0)))
val cond_other = lh_run(lh_block_tail([lh_let(13, lh_empty_array()), lh_for(lh_block([lh_if_stmt(cond_pred, [lh_append(lh_named_arr(99, "other"), [lh_arg(item)], lh_appended())])]), None)], lh_named_arr(13, "result")))
expect(cond_other.candidates.len()).to_equal(0)  # oracle: the guarded append fills a different array than the declared builder
val cond_seeded = lh_run(lh_block_tail([lh_let(13, lh_arr_expr(HirExprKind.ArrayLit([lh_int(1)], None))), lh_for(lh_block([lh_if_stmt(cond_pred, [lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())])]), None)], lh_named_arr(13, "result")))
expect(cond_seeded.candidates.len()).to_equal(0)  # oracle: a guarded append onto an array with initial content is not a fresh filter
val cond_assign_other = lh_run(lh_block_tail([lh_let(40, lh_int(0)), lh_for(lh_block([lh_if_stmt(cond_pred, [HirStmt(kind: HirStmtKind.Assign(lh_named(41, "other"), None, lh_int(1)), span: lh_span(3))])]), None)], lh_named(40, "acc")))
expect(cond_assign_other.candidates.len()).to_equal(0)  # oracle: a guarded assignment to another variable is not the declared accumulator's count
step("Use a loop that is not adjacent to the let")
val separated = lh_run(lh_block_tail([lh_let(13, lh_empty_array()), lh_stmt_expr(lh_int(1)), lh_for(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())]), None)], lh_named_arr(13, "result")))
expect(separated.candidates.len()).to_equal(0)  # oracle: only a let immediately followed by its loop is recognized
val trailing_let = lh_run(lh_block([lh_for(lh_block([]), None), lh_let(13, lh_empty_array())]))
expect(trailing_let.candidates.len()).to_equal(0)  # oracle: a let at the end of the block has no loop to pair with
```

</details>


</details>

#### refuses every append when the registry itself carries an admission error

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run the same builder loop against a registry with a negative symbol id registered
   - Expected: report.candidates.len() equals `0)  # oracle: one invalid registry entry poisons the whole registry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Run the same builder loop against a registry with a negative symbol id registered")
var bad = lh_registry()
bad.register(CollectionOperationSummary(
    symbol_id: -5, stable_name: "Array.bad", operation: HirPerfOperationKind.Append,
    cost: HirPerfCostClass.AmortizedConstant, output_cardinality: HirPerfCardinality.SameAsReceiver,
    enumeration: HirPerfEnumerationClass.None, expected_receiver: HirPerfReceiverKind.Array,
    signature_fingerprint: "bad", explicit_argument_count: 1,
    effects: HirPerfEffectFacts(reads: true, writes: true, allocates: true, throws: false, suspends: false, observable: false, unknown: false),
    allocation: HirPerfAllocationClass.BoundedPool, preserves_order: true, materializes: false,
    metadata_version: "stdlib-perf-v1", provenance: "bad", evidence_receipt: "bad"
))
val item = lh_named(12, "x")
val report = recognize_hir_function_loop_idioms_v1(lh_fn("f1", lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())]))), "rev-1", "dep-1", "src/spec_fixture.spl", bad)
expect(report.candidates.len()).to_equal(0)  # oracle: one invalid registry entry poisons the whole registry
expect(report.rejected_reasons[0]).to_contain("registry is invalid")  # oracle: the reason says the registry, not the call, is at fault
```

</details>

### HIR loop recognizer: folds

#### recognizes accumulator folds for every assignment operator and conditional counts

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fold with plain assignment and with each compound operator
   - Expected: plain.family equals `LoopIdiomFamily.OrderedFold)  # oracle: a seeded accumulator updated once per... (full value in folded executable source)`
   - Expected: plain.step_preview equals `Some("acc + x"))  # oracle: plain assignment uses the right side as the step`
   - Expected: plain.seed_preview equals `Some("0"))  # oracle: the seed is the let initializer`
   - Expected: plain.replacement_preview equals `"acc = items.iter().fold(0, (acc, x) -> acc + x)")  # oracle: fold(seed, (acc... (full value in folded executable source)`
   - Expected: plain.expected_old_text equals `"acc = 0\nfor x in items")  # oracle: the old text is the seed line and the l... (full value in folded executable source)`
   - Expected: plain.requires_eager_collect is false
   - Expected: plain.resolved_operation_symbol_id.? is false
   - Expected: report.raw_idioms[0].step_preview equals `Some(pair.1))  # oracle: a compound assignment becomes accumulator operator r... (full value in folded executable source)`
- Fold into a variable other than the declared accumulator
   - Expected: other.candidates.len() equals `0)  # oracle: the loop updates a different variable, so it is not this accumu... (full value in folded executable source)`
   - Expected: unnamed_target.candidates.len() equals `0)  # oracle: an assignment whose target is not a variable is not an accumula... (full value in folded executable source)`
- Count under a predicate, with a plain and a compound increment
   - Expected: counted.family equals `LoopIdiomFamily.OrderedFold)  # oracle: a conditional increment is a fold wit... (full value in folded executable source)`
   - Expected: counted.predicate_preview equals `Some("x > 0"))  # oracle: the predicate is surfaced separately`
   - Expected: counted.step_preview equals `Some("if x > 0: acc + 1 else: acc"))  # oracle: a miss keeps the accumulator`
   - Expected: assigned.step_preview equals `Some("if x > 0: 1 else: acc"))  # oracle: plain assignment under an if replac... (full value in folded executable source)`
- Fold into the iterated source itself
   - Expected: self_fold.raw_idioms[0].source_aliases_target_binding is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Fold with plain assignment and with each compound operator")
val item = lh_named(12, "x")
val acc = lh_named(40, "acc")
val sum_rhs = lh_expr(HirExprKind.Binary(HirBinOp.Add, acc, item))
val plain = lh_run(lh_fold_body(lh_block([HirStmt(kind: HirStmtKind.Assign(acc, None, sum_rhs), span: lh_span(3))]))).raw_idioms[0]
expect(plain.family).to_equal(LoopIdiomFamily.OrderedFold)  # oracle: a seeded accumulator updated once per element is an ordered fold
expect(plain.step_preview).to_equal(Some("acc + x"))  # oracle: plain assignment uses the right side as the step
expect(plain.seed_preview).to_equal(Some("0"))  # oracle: the seed is the let initializer
expect(plain.replacement_preview).to_equal("acc = items.iter().fold(0, (acc, x) -> acc + x)")  # oracle: fold(seed, (acc, var) -> step)
expect(plain.expected_old_text).to_equal("acc = 0\nfor x in items")  # oracle: the old text is the seed line and the loop header
expect(plain.requires_eager_collect).to_equal(false)  # oracle: a fold yields a value, not a collection
expect(plain.resolved_operation_symbol_id.?).to_equal(false)  # oracle: a fold needs no registry operation
val ops: [(HirAssignOp?, text)] = [
    (Some(HirAssignOp.Add), "acc + x"), (Some(HirAssignOp.Sub), "acc - x"),
    (Some(HirAssignOp.Mul), "acc * x"), (Some(HirAssignOp.Div), "acc / x"),
    (Some(HirAssignOp.Mod), "acc op x")
]
for pair in ops:
    val report = lh_run(lh_fold_body(lh_block([HirStmt(kind: HirStmtKind.Assign(acc, pair.0, item), span: lh_span(3))])))
    expect(report.raw_idioms[0].step_preview).to_equal(Some(pair.1))  # oracle: a compound assignment becomes accumulator operator right side; operators with no symbol render as op
step("Fold into a variable other than the declared accumulator")
val other = lh_run(lh_fold_body(lh_block([HirStmt(kind: HirStmtKind.Assign(lh_named(41, "other"), None, item), span: lh_span(3))])))
expect(other.candidates.len()).to_equal(0)  # oracle: the loop updates a different variable, so it is not this accumulator's fold
val unnamed_target = lh_run(lh_fold_body(lh_block([HirStmt(kind: HirStmtKind.Assign(lh_int(1), None, item), span: lh_span(3))])))
expect(unnamed_target.candidates.len()).to_equal(0)  # oracle: an assignment whose target is not a variable is not an accumulator update
step("Count under a predicate, with a plain and a compound increment")
val pred = lh_expr(HirExprKind.Binary(HirBinOp.Gt, item, lh_int(0)))
val counted = lh_run(lh_fold_body(lh_block([lh_if_stmt(pred, [HirStmt(kind: HirStmtKind.Assign(acc, Some(HirAssignOp.Add), lh_int(1)), span: lh_span(3))])]))).raw_idioms[0]
expect(counted.family).to_equal(LoopIdiomFamily.OrderedFold)  # oracle: a conditional increment is a fold with an if step
expect(counted.predicate_preview).to_equal(Some("x > 0"))  # oracle: the predicate is surfaced separately
expect(counted.step_preview).to_equal(Some("if x > 0: acc + 1 else: acc"))  # oracle: a miss keeps the accumulator
val assigned = lh_run(lh_fold_body(lh_block([lh_if_stmt(pred, [HirStmt(kind: HirStmtKind.Assign(acc, None, lh_int(1)), span: lh_span(3))])]))).raw_idioms[0]
expect(assigned.step_preview).to_equal(Some("if x > 0: 1 else: acc"))  # oracle: plain assignment under an if replaces the accumulator on a hit
step("Fold into the iterated source itself")
val self_fold = lh_run(lh_block_tail([lh_let(14, lh_int(0)), lh_for(lh_block([HirStmt(kind: HirStmtKind.Assign(lh_named(14, "items"), None, item), span: lh_span(3))]), None)], lh_named(14, "items")))
expect(self_fold.raw_idioms[0].source_aliases_target_binding).to_equal(true)  # oracle: the accumulator is the loop's iterated variable
```

</details>

### HIR loop recognizer: searches

#### recognizes any, all and find searches from an early return and its fallback

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Return true on a hit, falling back to false in the next statement
   - Expected: any_next.family equals `LoopIdiomFamily.AnySearch)  # oracle: early true with a false fallback is any(`
   - Expected: any_next.replacement_preview equals `"return items.iter().any(x -> x < 0)")  # oracle: the exit condition is the a... (full value in folded executable source)`
   - Expected: any_next.fallback_preview equals `Some("false"))  # oracle: the miss value is false`
   - Expected: any_next.region_id equals `"hir-search-1")  # oracle: search regions use the search prefix`
   - Expected: any_next.has_inner_return is true
   - Expected: any_next.expected_old_text equals `"for x in items")  # oracle: a search rewrites from the loop header`
- Take the fallback from the block's tail value
   - Expected: any_tail.family equals `LoopIdiomFamily.AnySearch)  # oracle: a tail value is a fallback as good as a... (full value in folded executable source)`
- Return false on a hit with a true fallback, with a plain and with a negated condition
   - Expected: all_plain.family equals `LoopIdiomFamily.AllSearch)  # oracle: early false with a true fallback is all(`
   - Expected: all_plain.replacement_preview equals `"return items.iter().all(x -> not (x < 0))")  # oracle: all() needs the compl... (full value in folded executable source)`
   - Expected: all_negated.replacement_preview equals `"return items.iter().all(x -> x < 0)")  # oracle: a negated exit condition is... (full value in folded executable source)`
- Return the element on a hit with a non-boolean fallback, with matching booleans, or with a non-literal fallback
   - Expected: found.family equals `LoopIdiomFamily.FindSearch)  # oracle: returning the element with a distinct ... (full value in folded executable source)`
   - Expected: found.replacement_preview equals `"match items.iter().find(x -> x < 0): case Some(x): x case None: -1")  # orac... (full value in folded executable source)`
   - Expected: found.fallback_preview equals `Some("-1"))  # oracle: the fallback text is carried`
   - Expected: same_bool.family equals `LoopIdiomFamily.FindSearch)  # oracle: returning true on both paths is not an... (full value in folded executable source)`
   - Expected: false_false.family equals `LoopIdiomFamily.FindSearch)  # oracle: returning false on both paths is not all(`
   - Expected: bool_hit_int_miss.family equals `LoopIdiomFamily.FindSearch)  # oracle: a non-boolean fallback cannot make thi... (full value in folded executable source)`
   - Expected: int_hit_bool_miss.family equals `LoopIdiomFamily.FindSearch)  # oracle: a non-boolean hit value cannot make th... (full value in folded executable source)`
- Offer no fallback, a fallback that is not a return, or a tail value without a loop before it
   - Expected: lh_search_report(pred, lh_bool(true), None, None).candidates.len() equals `0)  # oracle: without a fallback the loop's miss behaviour is unknown, so not... (full value in folded executable source)`
   - Expected: not_return.candidates.len() equals `0)  # oracle: a following statement that is not a return is not a fallback`
   - Expected: trailing.candidates.len() equals `0)  # oracle: the tail value only counts when the loop is the last statement`
   - Expected: bare_return.raw_idioms[0].fallback_preview equals `Some("()"))  # oracle: a bare return falls back to the unit value`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Return true on a hit, falling back to false in the next statement")
val item = lh_named(12, "x")
val pred = lh_expr(HirExprKind.Binary(HirBinOp.Lt, item, lh_int(0)))
val any_next = lh_search_report(pred, lh_bool(true), Some(lh_return_stmt(Some(lh_bool(false)))), None).raw_idioms[0]
expect(any_next.family).to_equal(LoopIdiomFamily.AnySearch)  # oracle: early true with a false fallback is any()
expect(any_next.replacement_preview).to_equal("return items.iter().any(x -> x < 0)")  # oracle: the exit condition is the any() predicate
expect(any_next.fallback_preview).to_equal(Some("false"))  # oracle: the miss value is false
expect(any_next.region_id).to_equal("hir-search-1")  # oracle: search regions use the search prefix
expect(any_next.has_inner_return).to_equal(true)  # oracle: a search returns from inside the loop
expect(any_next.expected_old_text).to_equal("for x in items")  # oracle: a search rewrites from the loop header
step("Take the fallback from the block's tail value")
val any_tail = lh_search_report(pred, lh_bool(true), None, Some(lh_bool(false))).raw_idioms[0]
expect(any_tail.family).to_equal(LoopIdiomFamily.AnySearch)  # oracle: a tail value is a fallback as good as a return statement
step("Return false on a hit with a true fallback, with a plain and with a negated condition")
val all_plain = lh_search_report(pred, lh_bool(false), Some(lh_return_stmt(Some(lh_bool(true)))), None).raw_idioms[0]
expect(all_plain.family).to_equal(LoopIdiomFamily.AllSearch)  # oracle: early false with a true fallback is all()
expect(all_plain.replacement_preview).to_equal("return items.iter().all(x -> not (x < 0))")  # oracle: all() needs the complement of the exit condition
val negated = lh_expr(HirExprKind.Unary(HirUnaryOp.Not, pred))
val all_negated = lh_search_report(negated, lh_bool(false), None, Some(lh_bool(true))).raw_idioms[0]
expect(all_negated.replacement_preview).to_equal("return items.iter().all(x -> x < 0)")  # oracle: a negated exit condition is already the all() predicate
step("Return the element on a hit with a non-boolean fallback, with matching booleans, or with a non-literal fallback")
val found = lh_search_report(pred, item, Some(lh_return_stmt(Some(lh_int(-1)))), None).raw_idioms[0]
expect(found.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: returning the element with a distinct fallback is find()
expect(found.replacement_preview).to_equal("match items.iter().find(x -> x < 0): case Some(x): x case None: -1")  # oracle: the match preserves the miss fallback
expect(found.fallback_preview).to_equal(Some("-1"))  # oracle: the fallback text is carried
val same_bool = lh_search_report(pred, lh_bool(true), Some(lh_return_stmt(Some(lh_bool(true)))), None).raw_idioms[0]
expect(same_bool.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: returning true on both paths is not any(), so it falls back to the find shape
val false_false = lh_search_report(pred, lh_bool(false), Some(lh_return_stmt(Some(lh_bool(false)))), None).raw_idioms[0]
expect(false_false.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: returning false on both paths is not all()
val bool_hit_int_miss = lh_search_report(pred, lh_bool(true), Some(lh_return_stmt(Some(lh_int(0)))), None).raw_idioms[0]
expect(bool_hit_int_miss.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: a non-boolean fallback cannot make this an any()
val int_hit_bool_miss = lh_search_report(pred, lh_int(5), Some(lh_return_stmt(Some(lh_bool(false)))), None).raw_idioms[0]
expect(int_hit_bool_miss.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: a non-boolean hit value cannot make this an any()
step("Offer no fallback, a fallback that is not a return, or a tail value without a loop before it")
expect(lh_search_report(pred, lh_bool(true), None, None).candidates.len()).to_equal(0)  # oracle: without a fallback the loop's miss behaviour is unknown, so nothing is offered
val not_return = lh_search_report(pred, lh_bool(true), Some(lh_stmt_expr(lh_int(1))), None)
expect(not_return.candidates.len()).to_equal(0)  # oracle: a following statement that is not a return is not a fallback
val trailing = lh_run(lh_block_tail([lh_for(lh_block([lh_if_stmt(pred, [lh_return_stmt(Some(lh_bool(true)))])]), None), lh_stmt_expr(lh_int(1))], lh_bool(false)))
expect(trailing.candidates.len()).to_equal(0)  # oracle: the tail value only counts when the loop is the last statement
val bare_return = lh_search_report(pred, lh_bool(true), Some(lh_return_stmt(None)), None)
expect(bare_return.raw_idioms[0].fallback_preview).to_equal(Some("()"))  # oracle: a bare return falls back to the unit value
```

</details>

<details>
<summary>Advanced: ignores loops whose body is not a single early-return if</summary>

#### ignores loops whose body is not a single early-return if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Return under an if that has an else branch, a tail value, or two statements
   - Expected: lh_run(lh_block([lh_for(lh_block([with_else]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len() equals `0)  # oracle: an if with an else is not a one-armed early exit`
   - Expected: lh_run(lh_block([lh_for(lh_block([then_tail]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len() equals `0)  # oracle: a then block that yields a value is not a bare return`
   - Expected: lh_run(lh_block([lh_for(lh_block([two_then]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len() equals `0)  # oracle: the then block must be exactly the return`
- Use a while loop, a loop with a label, and a loop whose then branch is a plain statement
   - Expected: while_report.candidates.len() equals `0)  # oracle: only for loops are recognized`
   - Expected: while_report.loop_regions_summarized equals `1)  # oracle: a while loop is still counted as a loop region`
   - Expected: lh_run(lh_block([labeled, lh_return_stmt(Some(lh_bool(false)))])).candidates.len() equals `0)  # oracle: a labeled loop is not matched`
   - Expected: lh_run(lh_block([plain_then, lh_return_stmt(Some(lh_bool(false)))])).candidates.len() equals `0)  # oracle: an if whose then branch is not a return is not a search`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Return under an if that has an else branch, a tail value, or two statements")
val item = lh_named(12, "x")
val pred = lh_expr(HirExprKind.Binary(HirBinOp.Lt, item, lh_int(0)))
val ret = lh_return_stmt(Some(lh_bool(true)))
val with_else = lh_stmt_expr(lh_expr(HirExprKind.If(pred, lh_block([ret]), Some(lh_block([])))))
expect(lh_run(lh_block([lh_for(lh_block([with_else]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len()).to_equal(0)  # oracle: an if with an else is not a one-armed early exit
val then_tail = lh_stmt_expr(lh_expr(HirExprKind.If(pred, lh_block_tail([ret], lh_int(1)), None)))
expect(lh_run(lh_block([lh_for(lh_block([then_tail]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len()).to_equal(0)  # oracle: a then block that yields a value is not a bare return
val two_then = lh_if_stmt(pred, [ret, ret])
expect(lh_run(lh_block([lh_for(lh_block([two_then]), None), lh_return_stmt(Some(lh_bool(false)))])).candidates.len()).to_equal(0)  # oracle: the then block must be exactly the return
step("Use a while loop, a loop with a label, and a loop whose then branch is a plain statement")
val while_loop = lh_stmt_expr(lh_expr(HirExprKind.While(pred, lh_block([lh_if_stmt(pred, [ret])]), None)))
val while_report = lh_run(lh_block([while_loop, lh_return_stmt(Some(lh_bool(false)))]))
expect(while_report.candidates.len()).to_equal(0)  # oracle: only for loops are recognized
expect(while_report.loop_regions_summarized).to_equal(1)  # oracle: a while loop is still counted as a loop region
val labeled = lh_stmt_expr(lh_expr(HirExprKind.For(SymbolId(id: 12), lh_named_arr(14, "items"), lh_block([lh_if_stmt(pred, [ret])]), Some("outer"))))
expect(lh_run(lh_block([labeled, lh_return_stmt(Some(lh_bool(false)))])).candidates.len()).to_equal(0)  # oracle: a labeled loop is not matched
val plain_then = lh_for(lh_block([lh_if_stmt(pred, [lh_stmt_expr(lh_int(1))])]), None)
expect(lh_run(lh_block([plain_then, lh_return_stmt(Some(lh_bool(false)))])).candidates.len()).to_equal(0)  # oracle: an if whose then branch is not a return is not a search
```

</details>


</details>

### HIR loop recognizer: entry points and counters

<details>
<summary>Advanced: counts nodes and loop regions, and refuses a negative function symbol on the block entry</summary>

#### counts nodes and loop regions, and refuses a negative function symbol on the block entry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize a body with a nested block, an assignment, a let and an expression statement
   - Expected: report.nodes_visited equals `13)  # oracle: one visit per node: outer block, nested stmt with its block, i... (full value in folded executable source)`
   - Expected: report.loop_regions_summarized equals `0)  # oracle: the body has no loop`
   - Expected: report.candidates.len() equals `0)  # oracle: no loop, no candidate`
- Call the block entry with a negative and a valid function symbol
   - Expected: refused.rejected_reasons equals `["invalid negative function_symbol_id"])  # oracle: a negative function symbo... (full value in folded executable source)`
   - Expected: refused.nodes_visited equals `0)  # oracle: the walk is not started`
   - Expected: accepted.candidates.len() equals `1)  # oracle: a non-negative symbol runs the walk`
   - Expected: accepted.loop_regions_summarized equals `1)  # oracle: one for loop`
   - Expected: accepted.raw_idioms[0].iterator_source_expr equals `"items")  # oracle: the named iterator expression renders by name even withou... (full value in folded executable source)`
   - Expected: accepted.raw_idioms[0].function_id equals `"f1")  # oracle: the caller's function id is stamped on the idiom`
   - Expected: accepted.findings[0].rule_code equals `"PERF-STYLE-001")  # oracle: findings carry the style rule`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-023
step("Summarize a body with a nested block, an assignment, a let and an expression statement")
val item = lh_named(12, "x")
val nested = HirStmt(kind: HirStmtKind.Block(lh_block([lh_stmt_expr(lh_int(1))])), span: lh_span(3))
val body = lh_block_tail([nested, lh_let(13, lh_empty_array()), lh_stmt_expr(lh_expr(HirExprKind.Block(lh_block([])))), lh_stmt_expr(lh_int(2))], lh_unit())
val report = lh_run(body)
expect(report.nodes_visited).to_equal(13)  # oracle: one visit per node: outer block, nested stmt with its block, inner stmt and int, let and its init, expression statement with block expression and its block, int statement and int, and the tail
expect(report.loop_regions_summarized).to_equal(0)  # oracle: the body has no loop
expect(report.candidates.len()).to_equal(0)  # oracle: no loop, no candidate
step("Call the block entry with a negative and a valid function symbol")
val loop_body = lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())]))
val refused = recognize_hir_block_loop_idioms_v1(loop_body, "f1", -1, "rev-1", "dep-1", "src/spec_fixture.spl", lh_registry())
expect(refused.rejected_reasons).to_equal(["invalid negative function_symbol_id"])  # oracle: a negative function symbol means the caller lost the function identity
expect(refused.nodes_visited).to_equal(0)  # oracle: the walk is not started
val accepted = recognize_hir_block_loop_idioms_v1(loop_body, "f1", 70, "rev-1", "dep-1", "src/spec_fixture.spl", lh_registry())
expect(accepted.candidates.len()).to_equal(1)  # oracle: a non-negative symbol runs the walk
expect(accepted.loop_regions_summarized).to_equal(1)  # oracle: one for loop
expect(accepted.raw_idioms[0].iterator_source_expr).to_equal("items")  # oracle: the named iterator expression renders by name even without parameters
expect(accepted.raw_idioms[0].function_id).to_equal("f1")  # oracle: the caller's function id is stamped on the idiom
expect(accepted.findings[0].rule_code).to_equal("PERF-STYLE-001")  # oracle: findings carry the style rule
```

</details>


</details>

<details>
<summary>Advanced: keeps walking through while loops, conditionals with else, and expression statements</summary>

#### keeps walking through while loops, conditionals with else, and expression statements

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Nest a builder loop inside a while loop and inside an if with an else
   - Expected: report_while.loop_regions_summarized equals `2)  # oracle: the while loop and the for loop inside it`
   - Expected: report_while.candidates.len() equals `1)  # oracle: the inner builder loop is still recognized`
   - Expected: report_if.candidates.len() equals `1)  # oracle: the else branch is walked like the then branch`
- Put a try, an await and a return in the while condition and append the loop's value
   - Expected: lh_map_report(while_value).raw_idioms[0].has_throw_or_try is true
   - Expected: lh_map_report(await_value).raw_idioms[0].has_await_or_yield is true
   - Expected: lh_map_report(return_value).candidates.len() equals `1)  # oracle: a return in a while condition is summarized without hiding the ... (full value in folded executable source)`
- Use a loop with a break in its body inside a while loop
   - Expected: lh_run(lh_block([break_loop])).loop_regions_summarized equals `1)  # oracle: a break inside a while body does not hide the loop`
   - Expected: lh_run(lh_block([yield_loop])).loop_regions_summarized equals `1)  # oracle: yield and return inside a while body are summarized, not recogn... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Nest a builder loop inside a while loop and inside an if with an else")
val item = lh_named(12, "x")
val inner = lh_builder_body(lh_block([lh_append(lh_named_arr(13, "result"), [lh_arg(item)], lh_appended())]))
val cond = lh_expr(HirExprKind.Binary(HirBinOp.Lt, item, lh_int(3)))
val inner_expr = lh_expr(HirExprKind.Block(inner))
val loop_in_while = lh_stmt_expr(lh_expr(HirExprKind.While(cond, lh_block([lh_stmt_expr(inner_expr)]), None)))
val report_while = lh_run(lh_block([loop_in_while]))
expect(report_while.loop_regions_summarized).to_equal(2)  # oracle: the while loop and the for loop inside it
expect(report_while.candidates.len()).to_equal(1)  # oracle: the inner builder loop is still recognized
val if_else = lh_stmt_expr(lh_expr(HirExprKind.If(cond, lh_block([]), Some(inner))))
val report_if = lh_run(lh_block([if_else]))
expect(report_if.candidates.len()).to_equal(1)  # oracle: the else branch is walked like the then branch
step("Put a try, an await and a return in the while condition and append the loop's value")
val while_value = lh_expr(HirExprKind.Block(lh_block([lh_stmt_expr(lh_expr(HirExprKind.While(lh_expr(HirExprKind.Try(cond)), lh_block([]), None)))])))
expect(lh_map_report(while_value).raw_idioms[0].has_throw_or_try).to_equal(true)  # oracle: a try in a while condition makes the enclosing append fallible
val await_value = lh_expr(HirExprKind.Block(lh_block([lh_stmt_expr(lh_expr(HirExprKind.While(lh_expr(HirExprKind.Await(cond)), lh_block([]), None)))])))
expect(lh_map_report(await_value).raw_idioms[0].has_await_or_yield).to_equal(true)  # oracle: an await in a while condition suspends the enclosing append
val return_value = lh_expr(HirExprKind.Block(lh_block([lh_stmt_expr(lh_expr(HirExprKind.While(lh_expr(HirExprKind.Return(Some(cond))), lh_block([]), None)))])))
expect(lh_map_report(return_value).candidates.len()).to_equal(1)  # oracle: a return in a while condition is summarized without hiding the append
step("Use a loop with a break in its body inside a while loop")
val break_loop = lh_stmt_expr(lh_expr(HirExprKind.While(cond, lh_block([lh_stmt_expr(lh_expr(HirExprKind.Break("", Some(item))))]), None)))
expect(lh_run(lh_block([break_loop])).loop_regions_summarized).to_equal(1)  # oracle: a break inside a while body does not hide the loop
val yield_loop = lh_stmt_expr(lh_expr(HirExprKind.While(cond, lh_block([lh_stmt_expr(lh_expr(HirExprKind.Yield(Some(item)))), lh_stmt_expr(lh_expr(HirExprKind.Return(None)))]), None)))
expect(lh_run(lh_block([yield_loop])).loop_regions_summarized).to_equal(1)  # oracle: yield and return inside a while body are summarized, not recognized
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-009`
- `REQ-017`
- `REQ-023`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `c0c8c7d83dd789fcc66d33ad24cc6ce7942fec47620e7dd83e49c253b7c9fe07`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `c0c8c7d83dd789fcc66d33ad24cc6ce7942fec47620e7dd83e49c253b7c9fe07`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `c0c8c7d83dd789fcc66d33ad24cc6ce7942fec47620e7dd83e49c253b7c9fe07`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/loop_idiom_recognizer_hir_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/loop_idiom_recognizer_hir_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/loop_idiom_recognizer_hir_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
