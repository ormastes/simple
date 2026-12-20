# collection_plan_loop_origin_mcdc_spec

> A collection-plan map node can retain the original canonical loop it was extracted from

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_loop_origin_mcdc_spec

A collection-plan map node can retain the original canonical loop it was extracted from

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
A collection-plan map node can retain the original canonical loop it was extracted from
(an array accumulator pushed once per element of a source array). The validator checks
that the retained region still matches the plan, so a plan cannot be edited into a
rewrite that disagrees with the code it came from. This spec builds a real typed HIR
region, extracts its plan, and breaks one fact of the retained region at a time.
Readers are planner authors who change the extractor or the validator.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.spl
## Compatibility and limitations
The HIR is built directly as typed values (the same fixture shape the extractor spec uses),
not parsed from source; parsing would add the frontend to the failure surface.
## Verification guidance and troubleshooting
A RED case prints the validator message; the message names the group of checks that
rejected the region, so compare it with the order in validate_collection_plan.

## Scenarios

### Loop origin retained on a mapping node

#### accepts the origin the extractor produced

- Validate the extracted plan untouched
- Verify it is accepted and the map node carries the origin


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Validate the extracted plan untouched")
val plan = valid_plan()
step("Verify it is accepted and the map node carries the origin")
expect(validate_collection_plan(plan).is_ok()).to_be(true)
expect(plan.nodes[1].loop_origin.is_some()).to_be(true)
```

</details>

#### refuses an origin on a node that is not an explicit mapping

- Change the node kind to filter, and give the mapping node a call argument
- Verify both give the explicit-mapping message


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Change the node kind to filter, and give the mapping node a call argument")
var kind_plan = valid_plan()
var kind_node = kind_plan.nodes[1]
kind_node.kind = CollectionPlanKind.Filter
kind_plan.nodes[1] = kind_node
var args_plan = valid_plan()
var args_node = args_plan.nodes[1]
args_node.call_arguments = [HirCallArg(has_name: false, name: "", value: var_of(1, false), span: Span.default())]
args_plan.nodes[1] = args_node
step("Verify both give the explicit-mapping message")
expect(validate_collection_plan(kind_plan).unwrap_err()).to_contain("explicit mapping node")
expect(validate_collection_plan(args_plan).unwrap_err()).to_contain("explicit mapping node")
```

</details>

#### refuses untyped operands and invalid or aliased symbols

- Break typing and symbol ids one at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break typing and symbol ids one at a time")
var untyped_loop = origin()
untyped_loop.original_loop.has_type_ = false
var untyped_mapped = origin()
untyped_mapped.mapped_expr.has_type_ = false
var bad_induction = origin()
bad_induction.induction_symbol = SymbolId(id: -1)
var bad_accumulator = origin()
bad_accumulator.accumulator_symbol = SymbolId(id: -1)
var bad_append = origin()
bad_append.append_symbol = SymbolId(id: -1)
var aliased = origin()
aliased.induction_symbol = aliased.accumulator_symbol
step("Verify each message")
expect(verdict(untyped_loop)).to_contain("untyped operands")
expect(verdict(untyped_mapped)).to_contain("untyped operands")
expect(verdict(bad_induction)).to_contain("invalid symbols")
expect(verdict(bad_accumulator)).to_contain("invalid symbols")
expect(verdict(bad_append)).to_contain("invalid symbols")
expect(verdict(aliased)).to_contain("aliases its accumulator")
```

</details>

<details>
<summary>Advanced: refuses a loop that is not a canonical for or whose binding drifted</summary>

#### refuses a loop that is not a canonical for or whose binding drifted

- Replace the loop with a unit literal, change the binding, and untype the iterable
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Replace the loop with a unit literal, change the binding, and untype the iterable")
var not_for = origin()
not_for.original_loop.kind = HirExprKind.UnitLit
var drifted = origin()
drifted.induction_symbol = SymbolId(id: 99)
var labelled = origin()
match labelled.original_loop.kind:
    case HirExprKind.For(binding, iter, body, _):
        labelled.original_loop.kind = HirExprKind.For(binding, iter, body, Some("outer"))
    case _: fail("fixture loop is not a for")
var untyped_iter = origin()
match untyped_iter.original_loop.kind:
    case HirExprKind.For(binding, iter, body, label):
        var plain = iter
        plain.has_type_ = false
        untyped_iter.original_loop.kind = HirExprKind.For(binding, plain, body, label)
    case _: fail("fixture loop is not a for")
step("Verify each message")
expect(verdict(not_for)).to_contain("not a canonical for")
expect(verdict(drifted)).to_contain("invalid iteration binding")
expect(verdict(labelled)).to_contain("invalid iteration binding")
expect(verdict(untyped_iter)).to_contain("invalid iteration binding")
```

</details>


</details>

#### refuses an origin whose input is not the original source

- Point the mapping node at a later node, and at a negative node
- Verify both give the original-source message


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Point the mapping node at a later node, and at a negative node")
var forward = valid_plan()
var forward_node = forward.nodes[1]
forward_node.inputs = [1]
forward.nodes[1] = forward_node
var negative = valid_plan()
var negative_node = negative.nodes[1]
negative_node.inputs = [-1]
negative.nodes[1] = negative_node
step("Verify both give the original-source message")
expect(validate_collection_plan(forward).unwrap_err()).to_contain("original source")
expect(validate_collection_plan(negative).unwrap_err()).to_contain("original source")
```

</details>

### Loop origin against the original region

#### refuses a region whose block shape changed

- Drop a statement, clear the value flag, untype the value, and return another variable
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Drop a statement, clear the value flag, untype the value, and return another variable")
var short = origin()
short.original_block.stmts = [short.original_block.stmts[0]]
var no_value = origin()
no_value.original_block.has = false
var untyped_value = origin()
untyped_value.original_block.value.has_type_ = false
var other_value = origin()
other_value.original_block.value = var_of(99, true)
var wrong_type = origin()
wrong_type.original_block.value = var_of(12, false)
step("Verify each is reported as disagreeing with the original region")
for changed in [short, no_value, untyped_value, other_value, wrong_type]:
    expect(verdict(changed)).to_contain("disagrees with original region")
```

</details>

#### refuses a region whose accumulator declaration changed

- Replace the declaration with an expression, another symbol, another type, an untyped or non-array or non-empty initializer
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Replace the declaration with an expression, another symbol, another type, an untyped or non-array or non-empty initializer")
val span = Span.default()
val base_init = empty_array_init()
var not_let = origin()
not_let.original_block.stmts[0] = stmt_expr(var_of(1, false))
var other_symbol = origin()
other_symbol.original_block.stmts[0] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 99), ty(true), base_init), span: span)
var other_type = origin()
other_type.original_block.stmts[0] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 12), ty(false), base_init), span: span)
var untyped_init = origin()
var untyped = base_init
untyped.has_type_ = false
untyped_init.original_block.stmts[0] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 12), ty(true), untyped), span: span)
var not_literal = origin()
not_literal.original_block.stmts[0] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 12), ty(true), var_of(5, true)), span: span)
var filled = origin()
var filled_init = base_init
filled_init.kind = HirExprKind.ArrayLit([var_of(1, false)], Some(ty(false)))
filled.original_block.stmts[0] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 12), ty(true), filled_init), span: span)
step("Verify each is reported as disagreeing with the original region")
for changed in [not_let, other_symbol, other_type, untyped_init, not_literal, filled]:
    expect(verdict(changed)).to_contain("disagrees with original region")
```

</details>

<details>
<summary>Advanced: refuses a region whose loop statement or iterable changed</summary>

#### refuses a region whose loop statement or iterable changed

- Swap the loop statement, use a different loop, and iterate another source
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Swap the loop statement, use a different loop, and iterate another source")
val span = Span.default()
var not_expr = origin()
not_expr.original_block.stmts[1] = HirStmt(kind: HirStmtKind.Let(SymbolId(id: 7), ty(false), var_of(1, false)), span: span)
var other_loop = origin()
other_loop.original_block.stmts[1] = stmt_expr(var_of(1, false))
var other_source = origin()
match other_source.original_loop.kind:
    case HirExprKind.For(binding, _, body, label):
        other_source.original_loop.kind = HirExprKind.For(binding, var_of(77, true), body, label)
        other_source.original_block.stmts[1] = stmt_expr(other_source.original_loop)
    case _: fail("fixture loop is not a for")
step("Verify each is reported as disagreeing with the original region")
for changed in [not_expr, other_loop, other_source]:
    expect(verdict(changed)).to_contain("disagrees with original region")
```

</details>


</details>

<details>
<summary>Advanced: refuses a loop body or mapped value that differs from the original append</summary>

#### refuses a loop body or mapped value that differs from the original append

- Add a body statement, give the body a value, and change the mapped expression and the append identity
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Add a body statement, give the body a value, and change the mapped expression and the append identity")
val span = Span.default()
var two_stmts = origin()
match two_stmts.original_loop.kind:
    case HirExprKind.For(binding, iter, body, label):
        var extended = body
        extended.stmts = [body.stmts[0], body.stmts[0]]
        two_stmts.original_loop.kind = HirExprKind.For(binding, iter, extended, label)
        two_stmts.original_block.stmts[1] = stmt_expr(two_stmts.original_loop)
    case _: fail("fixture loop is not a for")
var valued_body = origin()
match valued_body.original_loop.kind:
    case HirExprKind.For(binding, iter, body, label):
        var valued = body
        valued.has = true
        valued_body.original_loop.kind = HirExprKind.For(binding, iter, valued, label)
        valued_body.original_block.stmts[1] = stmt_expr(valued_body.original_loop)
    case _: fail("fixture loop is not a for")
var other_mapped = origin()
other_mapped.mapped_expr = var_of(77, false)
var other_append = origin()
other_append.append_symbol = SymbolId(id: 41)
step("Verify each is reported as disagreeing with the original region")
for changed in [two_stmts, valued_body, other_mapped, other_append]:
    expect(verdict(changed)).to_contain("disagrees with original region")
```

</details>


</details>

#### admits a literal mapped value that is not the induction variable

- Map every element to the literal 7 in both the origin and the retained loop
- Verify the validator accepts a literal mapping
   - Expected: verdict(literal) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Map every element to the literal 7 in both the origin and the retained loop")
var literal = origin()
val seven = HirExpr(kind: HirExprKind.IntLit(7, None), has_type_: true, type_: ty(false), span: Span.default())
literal.mapped_expr = seven
match literal.original_loop.kind:
    case HirExprKind.For(binding, iter, body, label):
        match body.stmts[0].kind:
            case HirStmtKind.Expr(call):
                match call.kind:
                    case HirExprKind.MethodCall(receiver, name, args, resolution):
                        val new_args = [HirCallArg(has_name: false, name: "", value: seven, span: Span.default())]
                        var new_call = call
                        new_call.kind = HirExprKind.MethodCall(receiver, name, new_args, resolution)
                        var new_body = body
                        new_body.stmts = [stmt_expr(new_call)]
                        literal.original_loop.kind = HirExprKind.For(binding, iter, new_body, label)
                        literal.original_block.stmts[1] = stmt_expr(literal.original_loop)
                    case _: fail("fixture call is not a method call")
            case _: fail("fixture body is not an expression")
    case _: fail("fixture loop is not a for")
step("Verify the validator accepts a literal mapping")
expect(verdict(literal)).to_equal("ok")
```

</details>

### Loop origin against the original append

#### refuses an append call that is untyped or on another receiver

- Untype the call, then give it an untyped, a foreign and a mistyped receiver
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Untype the call, then give it an untyped, a foreign and a mistyped receiver")
val base = origin()
var untyped = append_call(base)
untyped.has_type_ = false
var untyped_receiver = var_of(12, true)
untyped_receiver.has_type_ = false
val resolution = MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 40))
val good_args = [arg_of(var_of(13, false), false)]
step("Verify each is reported as disagreeing with the original region")
expect(verdict(with_loop_parts(base, nil, untyped, nil))).to_contain("disagrees with original region")
expect(verdict(with_loop_parts(base, nil, call_with(base, untyped_receiver, good_args, resolution), nil))).to_contain("disagrees")
expect(verdict(with_loop_parts(base, nil, call_with(base, var_of(99, true), good_args, resolution), nil))).to_contain("disagrees")
expect(verdict(with_loop_parts(base, nil, call_with(base, var_of(12, false), good_args, resolution), nil))).to_contain("disagrees")
```

</details>

#### refuses an append whose arguments or resolution differ

- Use no argument, a named argument, another value, and a trait resolution
- Verify each is reported as disagreeing with the original region


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Use no argument, a named argument, another value, and a trait resolution")
val base = origin()
val receiver = var_of(12, true)
val resolution = MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 40))
val trait_resolution = MethodResolution.TraitMethod(SymbolId(id: 10), SymbolId(id: 40))
step("Verify each is reported as disagreeing with the original region")
expect(verdict(with_loop_parts(base, nil, call_with(base, receiver, [], resolution), nil))).to_contain("disagrees")
expect(verdict(with_loop_parts(base, nil, call_with(base, receiver, [arg_of(var_of(13, false), true)], resolution), nil))).to_contain("disagrees")
expect(verdict(with_loop_parts(base, nil, call_with(base, receiver, [arg_of(var_of(5, false), false)], resolution), nil))).to_contain("disagrees")
expect(verdict(with_loop_parts(base, nil, call_with(base, receiver, [arg_of(var_of(13, false), false)], trait_resolution), nil))).to_contain("disagrees")
```

</details>

#### checks a mapped variable against the induction symbol and the element type

- Map a variable with another id, a variable of the wrong type, and the same by named variable
- Verify the disagreements and the accepted named variable
   - Expected: verdict(with_loop_parts(base, nil, ok_call, Some(named_ok))) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Map a variable with another id, a variable of the wrong type, and the same by named variable")
val base = origin()
val resolution = MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 40))
val named_ok = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 13), "x"), has_type_: true, type_: ty(false), span: Span.default())
val named_other = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 99), "x"), has_type_: true, type_: ty(false), span: Span.default())
val named_mistyped = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 13), "x"), has_type_: true, type_: ty(true), span: Span.default())
val other = var_of(99, false)
val mistyped = var_of(13, true)
step("Verify the disagreements and the accepted named variable")
for value in [other, mistyped, named_other, named_mistyped]:
    val call = call_with(base, var_of(12, true), [arg_of(value, false)], resolution)
    expect(verdict(with_loop_parts(base, nil, call, Some(value)))).to_contain("disagrees")
val ok_call = call_with(base, var_of(12, true), [arg_of(named_ok, false)], resolution)
expect(verdict(with_loop_parts(base, nil, ok_call, Some(named_ok)))).to_equal("ok")
```

</details>

#### accepts literal mapped values and refuses other expression kinds

- Map every element to a float, a lexeme, a bool and a unit literal
- Verify the literal kinds are admitted and the unit literal is not
   - Expected: verdict(with_loop_parts(base, nil, call, Some(value))) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Map every element to a float, a lexeme, a bool and a unit literal")
val base = origin()
val resolution = MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 40))
val float_lit = HirExpr(kind: HirExprKind.FloatLit(1.5, None), has_type_: true, type_: ty(false), span: Span.default())
val lexeme = HirExpr(kind: HirExprKind.FloatLexeme("1.5", None), has_type_: true, type_: ty(false), span: Span.default())
val bool_lit = HirExpr(kind: HirExprKind.BoolLit(true), has_type_: true, type_: ty(false), span: Span.default())
val unit_lit = HirExpr(kind: HirExprKind.UnitLit, has_type_: true, type_: ty(false), span: Span.default())
step("Verify the literal kinds are admitted and the unit literal is not")
for value in [float_lit, lexeme, bool_lit]:
    val call = call_with(base, var_of(12, true), [arg_of(value, false)], resolution)
    expect(verdict(with_loop_parts(base, nil, call, Some(value)))).to_equal("ok")
val unit_call = call_with(base, var_of(12, true), [arg_of(unit_lit, false)], resolution)
expect(verdict(with_loop_parts(base, nil, unit_call, Some(unit_lit)))).to_contain("disagrees")
```

</details>

#### refuses a source that is not a variable or that aliases the accumulator or induction variable

- Iterate a literal array, the accumulator variable, and the induction variable
- Verify each plan is refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Iterate a literal array, the accumulator variable, and the induction variable")
val base = origin()
val literal_source = HirExpr(kind: HirExprKind.ArrayLit([], Some(ty(false))), has_type_: true, type_: ty(true), span: Span.default())
step("Verify each plan is refused")
expect(validate_collection_plan(plan_with_source(literal_source, base)).unwrap_err()).to_contain("disagrees")
expect(validate_collection_plan(plan_with_source(var_of(12, true), base)).unwrap_err()).to_contain("disagrees")
expect(validate_collection_plan(plan_with_source(var_of(13, true), base)).unwrap_err()).to_contain("disagrees")
```

</details>

#### refuses a mapping node whose output type is not an array of the mapped type

- Give the mapping node a scalar output type
- Verify the region no longer matches


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Give the mapping node a scalar output type")
var plan = valid_plan()
var node = plan.nodes[1]
node.output_type = Some(ty(false))
plan.nodes[1] = node
step("Verify the region no longer matches")
expect(validate_collection_plan(plan).unwrap_err()).to_contain("disagrees")
```

</details>

<details>
<summary>Advanced: does not report a missing operation symbol for a node that retains a loop origin</summary>

#### does not report a missing operation symbol for a node that retains a loop origin

- Inventory the mapping node with its symbol removed, with and without the origin
- Verify only the bare node lacks an operation symbol


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Inventory the mapping node with its symbol removed, with and without the origin")
var with_origin = valid_plan().nodes[1]
with_origin.operation_symbol_id = None
var bare = with_origin
bare.loop_origin = None
step("Verify only the bare node lacks an operation symbol")
expect(collection_plan_unproven_facts(with_origin).contains("operation symbol")).to_be(false)
expect(collection_plan_unproven_facts(bare).contains("operation symbol")).to_be(true)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `470dea15d735a42cb8f3685c92d39d9d25cd60b6329162dcf140bf54386143ab`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `470dea15d735a42cb8f3685c92d39d9d25cd60b6329162dcf140bf54386143ab`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `470dea15d735a42cb8f3685c92d39d9d25cd60b6329162dcf140bf54386143ab`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **94/100**; effective score: **94/100**; blockers: **0**.

SSpec documentization score: 94/100
source: 01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_loop_origin_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
