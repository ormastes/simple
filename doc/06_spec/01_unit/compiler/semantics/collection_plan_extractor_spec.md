# collection_plan_extractor_spec

> Executable spec of typed HIR collection-chain extraction for the compiler

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 24 | 24 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_extractor_spec

Executable spec of typed HIR collection-chain extraction for the compiler

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/collection_plan_extractor_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of typed HIR collection-chain extraction for the compiler
engineers who own `src/compiler/35.semantics/perf/collection_plan_extractor.spl`
and the region discovery in `collection_plan_analysis` (REQ-003 collection
operation registry, REQ-007 logical CollectionPlan). The fixture registry admits
exact resolved method symbols; the resulting logical plan still lacks rewrite
proofs and must not trigger MIR substitution. The spec pins node ordering,
unresolved or absent metadata handling, receiver and arity mismatch, the
128-call chain bound, callback-derived distinct key types, source cardinality
(Exact for typed array literal slots, Unknown for variables, calls, repeats,
fixed-length variables, untyped and non-array inputs), and maximal-region
discovery around opaque user calls.

## Operator workflow
Run `simple test test/01_unit/compiler/semantics/collection_plan_extractor_spec.spl`.
The tests build resolved typed HIR (the cp_* helpers) and call production
logical-plan extraction and analysis; they do not compile or execute a
substituted plan. The enum frame-owner regression wraps admitted map and filter
calls in one array expression and requires two plans in source order with exact
operation ids and original source expressions, and a typed leaf must drain
without a plan or blocker.

## Compatibility and limitations
Literal Exact facts are also checked for consistency after plan mutation:
changing the retained literal length or forging Exact(99) must fail validation,
while the correct count and Unknown remain accepted. An effectful literal
element still gives one slot conditional on successful construction, and every
independent effect, cost, allocation, and rewrite proof stays unknown or false.
Structural validation does not authenticate arbitrary externally supplied
facts, and facts never confer callback, alias, memory, profitability, or rewrite
proofs. An unregistered receiver call terminates an already admitted chain
without being classified as a collection operation or executed twice. This spec
is not a measured performance claim.

## Verification guidance and troubleshooting
A cardinality failure means a literal slot count was forged, stale, or inferred
from a non-literal. An ordering failure means a chain was reordered or a
duplicate suffix plan appeared. A region failure means an opaque user call was
charged against the bound, granted operation authority, or hid an admitted
region, or an argument-owned region was dropped during pruning. A blocker
failure means a malformed use or an invalid registry was swallowed instead of
being reported with its function and source line.

## Scenarios

### typed CollectionPlan extraction

#### rejects stale literal counts and forged exact cardinality

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Revalidate exact cardinality against the retained source literal
   - Expected: validate_collection_plan(plan).is_ok() is true
   - Expected: validate_collection_plan(plan).is_err() is true
   - Expected: validate_collection_plan(plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Revalidate exact cardinality against the retained source literal")
val item = HirExpr(kind: HirExprKind.IntLit(7, nil), has_type_: true, type_: cp_int_type(), span: cp_span(1))
val literal = HirExpr(kind: HirExprKind.ArrayLit([item], Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
var plan = extract_unary_collection_plan(cp_call(literal, "map", 40, 3), 20, cp_registry()).unwrap()
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
var source = plan.nodes[0]
var changed = literal
changed.kind = HirExprKind.ArrayLit([item, item], Some(cp_int_type()))
source.source_expr = Some(changed)
plan.nodes[0] = source
expect(validate_collection_plan(plan).is_err()).to_equal(true)
source.source_expr = Some(literal)
var facts = source.facts
facts.cardinality = HirPerfCardinality.Exact(99)
source.facts = facts
plan.nodes[0] = source
expect(validate_collection_plan(plan).is_err()).to_equal(true)
```

</details>

#### allows unknown literal cardinality and preserves nonliteral evidence policy

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check consistency without demanding or manufacturing exact evidence
   - Expected: validate_collection_plan(plan).is_ok() is true
   - Expected: validate_collection_plan(plan).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Check consistency without demanding or manufacturing exact evidence")
val literal = HirExpr(kind: HirExprKind.ArrayLit([], Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
var plan = extract_unary_collection_plan(cp_call(literal, "map", 40, 3), 20, cp_registry()).unwrap()
var source = plan.nodes[0]
var facts = source.facts
facts.cardinality = HirPerfCardinality.Unknown("not supplied")
source.facts = facts
plan.nodes[0] = source
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
source.source_expr = Some(cp_source())
facts.cardinality = HirPerfCardinality.Exact(4)
source.facts = facts
plan.nodes[0] = source
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
```

</details>

#### derives exact cardinality only from typed array literal slots

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract empty and nonempty literal sources
   - Expected: empty_plan.nodes[0].facts.cardinality equals `HirPerfCardinality.Exact(0)`
   - Expected: full_plan.nodes[0].facts.cardinality equals `HirPerfCardinality.Exact(3)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract empty and nonempty literal sources")
val item = HirExpr(kind: HirExprKind.IntLit(7, nil), has_type_: true, type_: cp_int_type(), span: cp_span(1))
val empty = HirExpr(kind: HirExprKind.ArrayLit([], Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
val nonempty = HirExpr(kind: HirExprKind.ArrayLit([item, item, item], Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
val empty_plan = extract_unary_collection_plan(cp_call(empty, "map", 40, 3), 20, cp_registry()).unwrap()
val full_plan = extract_unary_collection_plan(cp_call(nonempty, "map", 40, 3), 20, cp_registry()).unwrap()
expect(empty_plan.nodes[0].facts.cardinality).to_equal(HirPerfCardinality.Exact(0))
expect(full_plan.nodes[0].facts.cardinality).to_equal(HirPerfCardinality.Exact(3))
```

</details>

#### does not infer cardinality from variables calls repeats or fixed array types

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Retain unknown source evidence outside ordinary array literals
   - Expected: collection_plan_source_facts(cp_source()).cardinality equals `unknown`
   - Expected: collection_plan_source_facts(call).cardinality equals `unknown`
   - Expected: collection_plan_source_facts(repeat).cardinality equals `unknown`
   - Expected: collection_plan_source_facts(fixed_source).cardinality equals `unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Retain unknown source evidence outside ordinary array literals")
val unknown = HirPerfCardinality.Unknown("source cardinality unavailable")
expect(collection_plan_source_facts(cp_source()).cardinality).to_equal(unknown)
val call = cp_call(cp_source(), "produce", 99, 2)
expect(collection_plan_source_facts(call).cardinality).to_equal(unknown)
val item = HirExpr(kind: HirExprKind.IntLit(7, nil), has_type_: true, type_: cp_int_type(), span: cp_span(1))
val count = HirExpr(kind: HirExprKind.IntLit(4, nil), has_type_: true, type_: cp_int_type(), span: cp_span(1))
val repeat = HirExpr(kind: HirExprKind.ArrayRepeat(item, count, Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
expect(collection_plan_source_facts(repeat).cardinality).to_equal(unknown)
var fixed_source = cp_source()
fixed_source.type_ = HirType(kind: HirTypeKind.Array(cp_int_type(), Some(4)), span: cp_span(1))
expect(collection_plan_source_facts(fixed_source).cardinality).to_equal(unknown)
```

</details>

#### keeps all rewrite evidence unknown for literals with effectful elements

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Count slots conditional on successful construction without evaluating elements
   - Expected: facts.cardinality equals `HirPerfCardinality.Exact(1)`
   - Expected: facts.effects.unknown is true
   - Expected: facts.cost equals `HirPerfCostClass.Unknown("source cost unavailable")`
   - Expected: facts.allocation equals `HirPerfAllocationClass.Unknown`
   - Expected: facts.equality_proven is false
   - Expected: facts.alias_proven is false
   - Expected: facts.callback_pure is false
   - Expected: facts.escape_proven is false
   - Expected: facts.profitability_proven is false
   - Expected: facts.evidence_receipt equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Count slots conditional on successful construction without evaluating elements")
var callee = cp_source()
callee.type_ = HirType(kind: HirTypeKind.Function([], cp_int_type(), []), span: cp_span(1))
val effectful = HirExpr(kind: HirExprKind.Call(callee, [], []), has_type_: true, type_: cp_int_type(), span: cp_span(1))
val literal = HirExpr(kind: HirExprKind.ArrayLit([effectful], Some(cp_int_type())), has_type_: true, type_: cp_array_type(), span: cp_span(1))
val facts = collection_plan_source_facts(literal)
expect(facts.cardinality).to_equal(HirPerfCardinality.Exact(1))
expect(facts.effects.unknown).to_equal(true)
expect(facts.cost).to_equal(HirPerfCostClass.Unknown("source cost unavailable"))
expect(facts.allocation).to_equal(HirPerfAllocationClass.Unknown)
expect(facts.equality_proven).to_equal(false)
expect(facts.alias_proven).to_equal(false)
expect(facts.callback_pure).to_equal(false)
expect(facts.escape_proven).to_equal(false)
expect(facts.profitability_proven).to_equal(false)
expect(facts.evidence_receipt).to_equal("")
```

</details>

#### does not grant cardinality to untyped or non-array-typed literals

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Require typed array HIR before producing even a slot count
   - Expected: collection_plan_source_facts(literal).cardinality equals `unknown`
   - Expected: collection_plan_source_facts(literal).cardinality equals `unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Require typed array HIR before producing even a slot count")
var literal = HirExpr(kind: HirExprKind.ArrayLit([], nil), has_type_: false, type_: cp_array_type(), span: cp_span(1))
val unknown = HirPerfCardinality.Unknown("source cardinality unavailable")
expect(collection_plan_source_facts(literal).cardinality).to_equal(unknown)
literal.has_type_ = true
literal.type_ = cp_unit_type()
expect(collection_plan_source_facts(literal).cardinality).to_equal(unknown)
```

</details>

#### orders a resolved map-filter chain from source to result

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract two admitted unary calls without granting rewrite proofs
   - Expected: plan.nodes.len() equals `3)  # oracle: a Source node plus the map and filter operation nodes`
   - Expected: plan.nodes[0].kind equals `CollectionPlanKind.Source`
   - Expected: plan.nodes[1].kind equals `CollectionPlanKind.Map`
   - Expected: plan.nodes[2].kind equals `CollectionPlanKind.Filter`
   - Expected: plan.nodes[2].inputs[0] equals `1)  # oracle: the filter consumes node 1, the map result`
   - Expected: plan.output_id equals `2)  # oracle: the last node, the filter, is the plan output`
   - Expected: plan.nodes[0].source_expr.? is true
   - Expected: plan.nodes[2].call_arguments.len() equals `1)  # oracle: the fixture call passes exactly one callback argument`
   - Expected: validate_collection_plan(plan).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract two admitted unary calls without granting rewrite proofs")
val mapped = cp_call(cp_source(), "map", 40, 3)
val filtered = cp_call(mapped, "filter", 41, 4)
val plan = extract_unary_collection_plan(filtered, 20, cp_registry()).unwrap()
expect(plan.nodes.len()).to_equal(3)  # oracle: a Source node plus the map and filter operation nodes
expect(plan.nodes[0].kind).to_equal(CollectionPlanKind.Source)
expect(plan.nodes[1].kind).to_equal(CollectionPlanKind.Map)
expect(plan.nodes[2].kind).to_equal(CollectionPlanKind.Filter)
expect(plan.nodes[2].inputs[0]).to_equal(1)  # oracle: the filter consumes node 1, the map result
expect(plan.output_id).to_equal(2)  # oracle: the last node, the filter, is the plan output
expect(plan.nodes[0].source_expr.?).to_equal(true)
expect(plan.nodes[2].call_arguments.len()).to_equal(1)  # oracle: the fixture call passes exactly one callback argument
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
expect(collection_plan_unproven_facts(plan.nodes[2])).to_contain("callback purity")
```

</details>

#### rejects missing metadata and unresolved call symbols

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Keep unregistered and unresolved calls out of the logical plan


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-003 REQ-007
step("Keep unregistered and unresolved calls out of the logical plan")
val unregistered = cp_call(cp_source(), "map", 99, 3)
expect(extract_unary_collection_plan(
    unregistered, 20, cp_registry()).is_err()).to_equal(true)
val unresolved = HirExpr(kind: HirExprKind.MethodCall(
    cp_source(), "map", [], MethodResolution.Unresolved),
    has_type_: true, type_: cp_array_type(), span: cp_span(3))
expect(extract_unary_collection_plan(
    unresolved, 20, cp_registry()).is_err()).to_equal(true)
```

</details>

#### rejects receiver mismatch and operations without a plan mapping

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Require a matching typed collection receiver and mapped semantics


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Require a matching typed collection receiver and mapped semantics")
val scalar = HirExpr(kind: HirExprKind.UnitLit,
    has_type_: true, type_: cp_unit_type(), span: cp_span(2))
expect(extract_unary_collection_plan(
    cp_call(scalar, "map", 40, 3), 20, cp_registry()).is_err()).to_equal(true)
var registry = cp_registry()
registry = cp_register(registry, 42, "Array.materialize",
    HirPerfOperationKind.Materialize, HirPerfCardinality.SameAsReceiver)
expect(extract_unary_collection_plan(
    cp_call(cp_source(), "materialize", 42, 3), 20, registry).is_err()).to_equal(true)
```

</details>

#### retains missing key evidence for keyed operations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Return a valid logical plan with an explicit rewrite blocker
   - Expected: validate_collection_plan(plan).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Return a valid logical plan with an explicit rewrite blocker")
var registry = cp_registry()
registry = cp_register(registry, 43, "Array.distinct_by",
    HirPerfOperationKind.DistinctBy, HirPerfCardinality.AtMostReceiver)
val plan = extract_unary_collection_plan(
    cp_call(cp_source(), "distinct_by", 43, 3), 20, registry).unwrap()
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
expect(collection_plan_unproven_facts(plan.nodes[1])).to_contain("key type")
```

</details>

#### derives a distinct key type from a resolved callback

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Carry a typed callback return into the logical plan
   - Expected: plan.nodes[1].key_type.? is true
   - Expected: missing does not contain `key type`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Carry a typed callback return into the logical plan")
var registry = cp_registry()
registry = cp_register(registry, 43, "Array.distinct_by",
    HirPerfOperationKind.DistinctBy, HirPerfCardinality.AtMostReceiver)
val callback_type = HirType(kind: HirTypeKind.Function(
    [cp_int_type()], cp_int_type(), []), span: cp_span(3))
val callback = HirExpr(kind: HirExprKind.NamedVar(
    SymbolId(id: 12), "key_fn"), has_type_: true,
    type_: callback_type, span: cp_span(3))
val keyed = HirExpr(kind: HirExprKind.MethodCall(
    cp_source(), "distinct_by", [HirCallArg(
        has_name: false, name: "", value: callback, span: cp_span(3))],
    MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 43))),
    has_type_: true, type_: cp_array_type(), span: cp_span(3))
val extraction = extract_unary_collection_plan(keyed, 20, registry)
val plan = extraction.unwrap()
expect(plan.nodes[1].key_type.?).to_equal(true)
val missing = collection_plan_unproven_facts(plan.nodes[1])
expect(missing.contains("key type")).to_equal(false)
```

</details>

### collection analysis discovers maximal regions

#### visits sibling expression frames once in source order through a transparent wrapper

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Expand an array wrapper then unwrap each present HIR work frame
   - Expected: result.blockers.len() equals `0)  # oracle: every call is admitted, so no blocker is reported`
   - Expected: result.plans.len() equals `2)  # oracle: the wrapper holds two independent admitted calls, one plan each`
   - Expected: result.plans[0].nodes[1].operation_symbol_id.unwrap() equals `40)  # oracle: 40 is the Array.map symbol id registered by cp_registry`
   - Expected: result.plans[1].nodes[1].operation_symbol_id.unwrap() equals `41)  # oracle: 41 is the Array.filter symbol id registered by cp_registry`
   - Expected: result.plans[0].nodes[0].source_expr.unwrap() equals `cp_source()`
   - Expected: result.plans[1].nodes[0].source_expr.unwrap() equals `cp_source()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Expand an array wrapper then unwrap each present HIR work frame")
val first = cp_call(cp_source(), "map", 40, 3)
val second = cp_call(cp_source(), "filter", 41, 4)
val wrapper = HirExpr(kind: HirExprKind.ArrayLit([first, second], Some(cp_array_type())),
    has_type_: true, type_: HirType(kind: HirTypeKind.Array(cp_array_type(), nil), span: cp_span(2)),
    span: cp_span(2))
val result = collect_collection_expr_plans_v1(wrapper, 20, cp_registry())
expect(result.blockers.len()).to_equal(0)  # oracle: every call is admitted, so no blocker is reported
expect(result.plans.len()).to_equal(2)  # oracle: the wrapper holds two independent admitted calls, one plan each
expect(result.plans[0].nodes[1].operation_symbol_id.unwrap()).to_equal(40)  # oracle: 40 is the Array.map symbol id registered by cp_registry
expect(result.plans[1].nodes[1].operation_symbol_id.unwrap()).to_equal(41)  # oracle: 41 is the Array.filter symbol id registered by cp_registry
expect(result.plans[0].nodes[0].source_expr.unwrap()).to_equal(cp_source())
expect(result.plans[1].nodes[0].source_expr.unwrap()).to_equal(cp_source())
```

</details>

#### drains leaf frames without manufacturing an optional payload or a plan

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Drain the work stack after visiting a typed leaf
   - Expected: result.plans.len() equals `0)  # oracle: a typed leaf is not an operation, so no plan is produced`
   - Expected: result.blockers.len() equals `0)  # oracle: a typed leaf is not a failure, so no blocker is reported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Drain the work stack after visiting a typed leaf")
val result = collect_collection_expr_plans_v1(cp_source(), 20, cp_registry())
expect(result.plans.len()).to_equal(0)  # oracle: a typed leaf is not an operation, so no plan is produced
expect(result.blockers.len()).to_equal(0)  # oracle: a typed leaf is not a failure, so no blocker is reported
```

</details>

#### keeps independent admitted regions on both sides of an opaque call

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Separate inner map from outer filter across a user method
   - Expected: result.plans.len() equals `2)  # oracle: the opaque user call splits the chain into two independent regions`
   - Expected: result.blockers.len() equals `0)  # oracle: both regions are admitted, so no blocker is reported`
   - Expected: result.plans[0].nodes.len() equals `2)  # oracle: each region is a Source node plus one operation node`
   - Expected: result.plans[1].nodes.len() equals `2)  # oracle: each region is a Source node plus one operation node`
   - Expected: result.plans[0].nodes[1].operation_symbol_id.unwrap() equals `41)  # oracle: the outer region is the filter, symbol 41`
   - Expected: result.plans[1].nodes[1].operation_symbol_id.unwrap() equals `40)  # oracle: the inner region is the map, symbol 40`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Separate inner map from outer filter across a user method")
val inner = cp_call(cp_source(), "map", 40, 3)
val opaque = cp_call(inner, "user_transform", 900, 4)
val result = collect_collection_expr_plans_v1(
    cp_call(opaque, "filter", 41, 5), 20, cp_registry())
expect(result.plans.len()).to_equal(2)  # oracle: the opaque user call splits the chain into two independent regions
expect(result.blockers.len()).to_equal(0)  # oracle: both regions are admitted, so no blocker is reported
expect(result.plans[0].nodes.len()).to_equal(2)  # oracle: each region is a Source node plus one operation node
expect(result.plans[1].nodes.len()).to_equal(2)  # oracle: each region is a Source node plus one operation node
expect(result.plans[0].nodes[1].operation_symbol_id.unwrap()).to_equal(41)  # oracle: the outer region is the filter, symbol 41
expect(result.plans[1].nodes[1].operation_symbol_id.unwrap()).to_equal(40)  # oracle: the inner region is the map, symbol 40
```

</details>

#### counts admitted operations rather than an opaque source against the bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Accept 128 admitted calls above one opaque source and reject 129
   - Expected: accepted.is_ok() is true
   - Expected: accepted.unwrap().nodes.len() equals `129)  # oracle: 128 admitted map calls plus one opaque source node; the sourc... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Accept 128 admitted calls above one opaque source and reject 129")
var chain = cp_call(cp_source(), "load_rows", 900, 2)
for i in 0..128:
    chain = cp_call(chain, "map", 40, i + 3)
val accepted = extract_unary_collection_plan(chain, 20, cp_registry())
expect(accepted.is_ok()).to_equal(true)
expect(accepted.unwrap().nodes.len()).to_equal(129)  # oracle: 128 admitted map calls plus one opaque source node; the source is not charged against the 128-call bound
val too_long = cp_call(chain, "map", 40, 131)
expect(extract_unary_collection_plan(
    too_long, 20, cp_registry()).is_err()).to_equal(true)
```

</details>

#### retains a user method as the opaque source of an admitted chain

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract map-filter above a typed user-produced collection
   - Expected: result.plans.len() equals `1)  # oracle: one chain above the opaque source yields one plan`
   - Expected: result.blockers.len() equals `0)  # oracle: the region is admitted, so no blocker is reported`
   - Expected: plan.nodes.len() equals `3)  # oracle: the opaque Source node plus the map and filter operation nodes`
   - Expected: plan.nodes[0].source_expr.unwrap() equals `produced`
   - Expected: plan.nodes[0].facts.effects.unknown is true
   - Expected: plan.nodes[1].operation_symbol_id.unwrap() equals `40)  # oracle: node 1 is the map call, symbol 40`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract map-filter above a typed user-produced collection")
val produced = cp_call(cp_source(), "load_rows", 900, 2)
val chain = cp_call(cp_call(produced, "map", 40, 3), "filter", 41, 4)
val result = collect_collection_expr_plans_v1(chain, 20, cp_registry())
expect(result.plans.len()).to_equal(1)  # oracle: one chain above the opaque source yields one plan
expect(result.blockers.len()).to_equal(0)  # oracle: the region is admitted, so no blocker is reported
val plan = result.plans[0]
expect(plan.nodes.len()).to_equal(3)  # oracle: the opaque Source node plus the map and filter operation nodes
expect(plan.nodes[0].source_expr.unwrap()).to_equal(produced)
expect(plan.nodes[0].facts.effects.unknown).to_equal(true)
expect(plan.nodes[1].operation_symbol_id.unwrap()).to_equal(40)  # oracle: node 1 is the map call, symbol 40
```

</details>

#### keeps an unresolved source call opaque without granting operation authority

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Preserve a typed source while admitting only the resolved outer map
   - Expected: plan.nodes.len() equals `2)  # oracle: the unresolved source stays a Source node and the map is the on... (full value in folded executable source)`
   - Expected: plan.nodes[0].source_expr.unwrap() equals `produced`
   - Expected: plan.nodes[0].operation_symbol_id.? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Preserve a typed source while admitting only the resolved outer map")
val produced = HirExpr(kind: HirExprKind.MethodCall(
    cp_source(), "load_rows", [], MethodResolution.Unresolved),
    has_type_: true, type_: cp_array_type(), span: cp_span(2))
val plan = extract_unary_collection_plan(
    cp_call(produced, "map", 40, 3), 20, cp_registry()).unwrap()
expect(plan.nodes.len()).to_equal(2)  # oracle: the unresolved source stays a Source node and the map is the only operation node
expect(plan.nodes[0].source_expr.unwrap()).to_equal(produced)
expect(collection_plan_unproven_facts(plan.nodes[0])).to_contain("effects")
expect(plan.nodes[0].operation_symbol_id.?).to_equal(false)
```

</details>

#### still rejects an untyped opaque source

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Require a source type even when source operation metadata is absent
   - Expected: result.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Require a source type even when source operation metadata is absent")
var produced = cp_call(cp_source(), "load_rows", 900, 2)
produced.has_type_ = false
val result = extract_unary_collection_plan(
    cp_call(produced, "map", 40, 3), 20, cp_registry())
expect(result.is_err()).to_equal(true)
```

</details>

#### discovers one maximal plan for a nested admitted chain

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a resolved map-filter region
   - Expected: result.plans.len() equals `1)  # oracle: a nested map-filter chain is one maximal region, with no extra ... (full value in folded executable source)`
   - Expected: result.plans[0].nodes.len() equals `3)  # oracle: Source, map, and filter nodes`
   - Expected: result.blockers.len() equals `0)  # oracle: the region is admitted, so no blocker is reported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Analyze a resolved map-filter region")
val chain = cp_call(cp_call(cp_source(), "map", 40, 3), "filter", 41, 4)
val result = collect_collection_expr_plans_v1(chain, 20, cp_registry())
expect(result.plans.len()).to_equal(1)  # oracle: a nested map-filter chain is one maximal region, with no extra suffix plan
expect(result.plans[0].nodes.len()).to_equal(3)  # oracle: Source, map, and filter nodes
expect(result.blockers.len()).to_equal(0)  # oracle: the region is admitted, so no blocker is reported
```

</details>

#### finds an admitted inner region beneath an unregistered user method

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Traverse a user call without attributing builtin meaning to its name
   - Expected: result.plans.len() equals `1)  # oracle: only the inner map is admitted, because the user call is not a ... (full value in folded executable source)`
   - Expected: result.plans[0].nodes.len() equals `2)  # oracle: the inner region is a Source node plus the map`
   - Expected: result.plans[0].nodes[1].operation_symbol_id.unwrap() equals `40)  # oracle: 40 is the Array.map symbol id registered by cp_registry`
   - Expected: result.blockers.len() equals `0)  # oracle: the admitted region produces no blocker`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Traverse a user call without attributing builtin meaning to its name")
val mapped = cp_call(cp_source(), "map", 40, 3)
val user_call = cp_call(mapped, "filter", 900, 4)
val result = collect_collection_expr_plans_v1(user_call, 20, cp_registry())
expect(result.plans.len()).to_equal(1)  # oracle: only the inner map is admitted, because the user call is not a registered operation
expect(result.plans[0].nodes.len()).to_equal(2)  # oracle: the inner region is a Source node plus the map
expect(result.plans[0].nodes[1].operation_symbol_id.unwrap()).to_equal(40)  # oracle: 40 is the Array.map symbol id registered by cp_registry
expect(result.blockers.len()).to_equal(0)  # oracle: the admitted region produces no blocker
```

</details>

#### retains a located blocker for malformed admitted metadata use

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject an admitted operation whose result type is unavailable
   - Expected: result.plans.len() equals `0)  # oracle: the malformed call yields no plan`
   - Expected: result.blockers.len() equals `1)  # oracle: exactly one located blocker is reported for the malformed call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Reject an admitted operation whose result type is unavailable")
var bad_call = cp_call(cp_source(), "map", 40, 8)
bad_call.has_type_ = false
val result = collect_collection_expr_plans_v1(bad_call, 20, cp_registry())
expect(result.plans.len()).to_equal(0)  # oracle: the malformed call yields no plan
expect(result.blockers.len()).to_equal(1)  # oracle: exactly one located blocker is reported for the malformed call
expect(result.blockers[0]).to_contain("function=20")
expect(result.blockers[0]).to_contain("line=8")
expect(result.blockers[0]).to_contain("no resolved result type")
```

</details>

#### traverses argument-owned regions when pruning an extracted receiver chain

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Retain nested callback expression discovery after maximal extraction
   - Expected: result.plans.len() equals `2)  # oracle: the outer filter chain and the argument-owned map chain are two... (full value in folded executable source)`
   - Expected: result.plans[0].nodes[1].operation_symbol_id.unwrap() equals `41)  # oracle: plan 0 is the outer filter, symbol 41`
   - Expected: result.plans[1].nodes[1].operation_symbol_id.unwrap() equals `40)  # oracle: plan 1 is the argument-owned map, symbol 40`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Retain nested callback expression discovery after maximal extraction")
val inner = cp_call(cp_source(), "map", 40, 7)
val outer = HirExpr(kind: HirExprKind.MethodCall(
    cp_source(), "filter", [HirCallArg(has_name: false, name: "",
        value: inner, span: cp_span(7))],
    MethodResolution.InstanceMethod(SymbolId(id: 10), SymbolId(id: 41))),
    has_type_: true, type_: cp_array_type(), span: cp_span(8))
val result = collect_collection_expr_plans_v1(outer, 20, cp_registry())
expect(result.plans.len()).to_equal(2)  # oracle: the outer filter chain and the argument-owned map chain are two regions
expect(result.plans[0].nodes[1].operation_symbol_id.unwrap()).to_equal(41)  # oracle: plan 0 is the outer filter, symbol 41
expect(result.plans[1].nodes[1].operation_symbol_id.unwrap()).to_equal(40)  # oracle: plan 1 is the argument-owned map, symbol 40
```

</details>

#### rejects an invalid registry before discovering regions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Preserve registry failure rather than publishing admitted plans
   - Expected: result.plans.len() equals `0)  # oracle: an invalid registry publishes no plan`
   - Expected: result.blockers.len() equals `1)  # oracle: the registry failure is reported as exactly one blocker`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Preserve registry failure rather than publishing admitted plans")
var registry = cp_registry()
registry.errors.push("fixture registry failure")
val result = collect_collection_expr_plans_v1(
    cp_call(cp_source(), "map", 40, 3), 20, registry)
expect(result.plans.len()).to_equal(0)  # oracle: an invalid registry publishes no plan
expect(result.blockers.len()).to_equal(1)  # oracle: the registry failure is reported as exactly one blocker
expect(result.blockers[0]).to_contain("registry is invalid")
```

</details>

#### does not manufacture plans for an empty registry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze a call without any admitted operation contracts
   - Expected: result.plans.len() equals `0)  # oracle: an empty registry admits no operation, so no plan is produced`
   - Expected: result.blockers.len() equals `0)  # oracle: an empty registry is not an error, so no blocker is reported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Analyze a call without any admitted operation contracts")
val result = collect_collection_expr_plans_v1(
    cp_call(cp_source(), "map", 40, 3), 20,
    CollectionOperationRegistry.new("empty-v1"))
expect(result.plans.len()).to_equal(0)  # oracle: an empty registry admits no operation, so no plan is produced
expect(result.blockers.len()).to_equal(0)  # oracle: an empty registry is not an error, so no blocker is reported
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 24 |
| Active scenarios | 24 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-007`
- `REQ-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `96be50b9957a67fb0a1c7f78e6ec439af02c9eb8b40ac01a6c5e19c9645a86fb`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `96be50b9957a67fb0a1c7f78e6ec439af02c9eb8b40ac01a6c5e19c9645a86fb`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `96be50b9957a67fb0a1c7f78e6ec439af02c9eb8b40ac01a6c5e19c9645a86fb`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/collection_plan_extractor_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/collection_plan_extractor_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/collection_plan_extractor_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
