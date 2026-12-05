# collection_plan_loop_spec

> Executable spec of canonical typed loop provenance for the compiler engineers

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_loop_spec

Executable spec of canonical typed loop provenance for the compiler engineers

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/collection_plan_loop_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of canonical typed loop provenance for the compiler engineers
who own collection-plan analysis in `src/compiler/35.semantics/perf` (REQ-007,
the logical CollectionPlan). The accepted region is a fresh empty array local,
one unlabelled for-loop over an independently typed array, one resolved admitted
append of the induction binding, and the final accumulator. The spec pins that
such a region becomes a Source -> Map plan that keeps its loop origin (original
loop, mapped operand, append symbol) without a fabricated callback or operation
symbol, and that stale, forged, or unsupported variations are refused.

## Operator workflow
Run `simple test test/01_unit/compiler/semantics/collection_plan_loop_spec.spl`.
Every fixture is hand-built HIR (the cl_* helpers), so no parser state, runtime
capture, or profile file is needed. The generated manual lists each scenario in
order with its step flow.

## Compatibility and limitations
HIR is constructed by hand, so the spec pins extraction and validation, not
frontend resolution. Complete chain/loop equivalence, filters, general
expressions, physical rewrites, engine parity, and measured performance remain
outside this increment; these unit scenarios do not certify a MIR rewrite.

## Verification guidance and troubleshooting
A failing extraction scenario means an unsupported dependency (accumulator
read, captured binding, unknown append symbol, label, extra statement, or a
different final accumulator) was admitted. A failing validation scenario means
stale evidence (altered append symbol, untyped mapped operand, replaced
mapping, mutated source output type, duplicated or source-node origin) was
accepted. A failing acceptance scenario means structurally equal array types at
different source spans were treated as different, or the shared collector
rediscovered the append shell.

## Scenarios

### canonical typed loop origin

<details>
<summary>Advanced: rejects stale source node type even when loop provenance is unchanged</summary>

#### rejects stale source node type even when loop provenance is unchanged

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract the canonical loop plan and give its source node a Bool output type
   - Expected: validate_collection_plan(plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract the canonical loop plan and give its source node a Bool output type")
var plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
var source = plan.nodes[0]
source.output_type = Some(HirType(kind: HirTypeKind.Bool, span: Span.default()))
plan.nodes[0] = source
expect(validate_collection_plan(plan).is_err()).to_equal(true)
```

</details>


</details>

#### retains a typed identity mapping without inventing a callback or map symbol

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract the canonical loop and read back its Source and Map nodes
   - Expected: plan.nodes.len() equals `2)  # oracle: the loop collapses to a Source node plus one Map node`
   - Expected: plan.nodes[1].kind equals `CollectionPlanKind.Map`
   - Expected: plan.nodes[1].operation_symbol_id.? is false
   - Expected: plan.nodes[1].call_arguments.len() equals `0)  # oracle: the loop body supplies no callback, so no call argument may be ... (full value in folded executable source)`
   - Expected: plan.nodes[1].loop_origin.unwrap().append_symbol.id equals `40)  # oracle: 40 is the symbol id that cl_registry registers for fixture.append`
   - Expected: plan.nodes[1].loop_origin.unwrap().mapped_expr equals `cl_var(13, false)`
   - Expected: plan.nodes[1].facts.effects.unknown is true
   - Expected: plan.nodes[1].facts.callback_pure is false
   - Expected: validate_collection_plan(plan).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract the canonical loop and read back its Source and Map nodes")
val plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
expect(plan.nodes.len()).to_equal(2)  # oracle: the loop collapses to a Source node plus one Map node
expect(plan.nodes[1].kind).to_equal(CollectionPlanKind.Map)
expect(plan.nodes[1].operation_symbol_id.?).to_equal(false)
expect(plan.nodes[1].call_arguments.len()).to_equal(0)  # oracle: the loop body supplies no callback, so no call argument may be invented
expect(plan.nodes[1].loop_origin.unwrap().append_symbol.id).to_equal(40)  # oracle: 40 is the symbol id that cl_registry registers for fixture.append
expect(plan.nodes[1].loop_origin.unwrap().mapped_expr).to_equal(cl_var(13, false))
expect(plan.nodes[1].facts.effects.unknown).to_equal(true)
expect(plan.nodes[1].facts.callback_pure).to_equal(false)
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
```

</details>

#### rejects accumulator reads captured bindings unknown append and labels

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract loops whose append reads the accumulator, a captured binding, an unknown append symbol, or carries a label
   - Expected: extract_canonical_collection_loop(cl_block(12, 40, nil), 20, cl_registry()).is_err() is true
   - Expected: extract_canonical_collection_loop(cl_block(99, 40, nil), 20, cl_registry()).is_err() is true
   - Expected: extract_canonical_collection_loop(cl_block(13, 99, nil), 20, cl_registry()).is_err() is true
   - Expected: extract_canonical_collection_loop(cl_block(13, 40, Some("label")), 20, cl_registry()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Extract loops whose append reads the accumulator, a captured binding, an unknown append symbol, or carries a label")
expect(extract_canonical_collection_loop(cl_block(12, 40, nil), 20, cl_registry()).is_err()).to_equal(true)
expect(extract_canonical_collection_loop(cl_block(99, 40, nil), 20, cl_registry()).is_err()).to_equal(true)
expect(extract_canonical_collection_loop(cl_block(13, 99, nil), 20, cl_registry()).is_err()).to_equal(true)
expect(extract_canonical_collection_loop(cl_block(13, 40, Some("label")), 20, cl_registry()).is_err()).to_equal(true)
```

</details>

#### rejects extra statements and a different final accumulator

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Add an extra statement, then change the final accumulator, and extract each region
   - Expected: extract_canonical_collection_loop(block, 20, cl_registry()).is_err() is true
   - Expected: extract_canonical_collection_loop(block, 20, cl_registry()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Add an extra statement, then change the final accumulator, and extract each region")
var block = cl_block(13, 40, nil)
block.stmts.push(block.stmts[1])
expect(extract_canonical_collection_loop(block, 20, cl_registry()).is_err()).to_equal(true)
block = cl_block(13, 40, nil)
block.value = cl_var(14, true)
expect(extract_canonical_collection_loop(block, 20, cl_registry()).is_err()).to_equal(true)
```

</details>

#### rejects duplicate origins and source origins

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Set an operation symbol on the map node, then give the source node a loop origin, and validate each plan
   - Expected: validate_collection_plan(plan).is_err() is true
   - Expected: validate_collection_plan(plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Set an operation symbol on the map node, then give the source node a loop origin, and validate each plan")
var plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
var node = plan.nodes[1]
node.operation_symbol_id = Some(40)
plan.nodes[1] = node
expect(validate_collection_plan(plan).is_err()).to_equal(true)
plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
node = plan.nodes[0]
node.loop_origin = plan.nodes[1].loop_origin
plan.nodes[0] = node
expect(validate_collection_plan(plan).is_err()).to_equal(true)
```

</details>

#### rejects stale origin operands and append identity

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Alter the origin append symbol, then remove the typing of the mapped operand, and validate each plan
   - Expected: validate_collection_plan(plan).is_err() is true
   - Expected: validate_collection_plan(plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Alter the origin append symbol, then remove the typing of the mapped operand, and validate each plan")
var plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
var node = plan.nodes[1]
var origin = node.loop_origin.unwrap()
origin.append_symbol = SymbolId(id: 99)
node.loop_origin = Some(origin)
plan.nodes[1] = node
expect(validate_collection_plan(plan).is_err()).to_equal(true)
plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
node = plan.nodes[1]
origin = node.loop_origin.unwrap()
var mapped = origin.mapped_expr
mapped.has_type_ = false
origin.mapped_expr = mapped
node.loop_origin = Some(origin)
plan.nodes[1] = node
expect(validate_collection_plan(plan).is_err()).to_equal(true)
```

</details>

#### rejects a forged induction type that disagrees with the source element

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Replace the loop source type with a Bool array while the induction binding stays an integer, then extract
   - Expected: extract_canonical_collection_loop(block, 20, cl_registry()).is_err() is true
   - Expected: checked is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Replace the loop source type with a Bool array while the induction binding stays an integer, then extract")
var block = cl_block(13, 40, nil)
var checked = false
match block.stmts[1].kind:
    case HirStmtKind.Expr(loop_expr):
        match loop_expr.kind:
            case HirExprKind.For(binding, source, body, label):
                var changed_source = source
                val boolean = HirType(kind: HirTypeKind.Bool, span: Span.default())
                changed_source.type_ = HirType(kind: HirTypeKind.Array(boolean, nil), span: Span.default())
                var changed_loop = loop_expr
                changed_loop.kind = HirExprKind.For(binding, changed_source, body, label)
                block.stmts[1] = HirStmt(kind: HirStmtKind.Expr(changed_loop), span: Span.default())
                expect(extract_canonical_collection_loop(block, 20, cl_registry()).is_err()).to_equal(true)
                checked = true
            case _: fail("fixture must contain for loop")
    case _: fail("fixture must contain loop expression")
expect(checked).to_equal(true)
```

</details>

#### rejects origin mappings that differ from the original append body

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Replace the origin mapping with an integer literal and validate the plan
   - Expected: validate_collection_plan(plan).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Replace the origin mapping with an integer literal and validate the plan")
var plan = extract_canonical_collection_loop(cl_block(13, 40, nil), 20, cl_registry()).unwrap()
var node = plan.nodes[1]
var origin = node.loop_origin.unwrap()
origin.mapped_expr = HirExpr(kind: HirExprKind.IntLit(7, nil), has_type_: true,
    type_: cl_type(false), span: Span.default())
node.loop_origin = Some(origin)
plan.nodes[1] = node
expect(validate_collection_plan(plan).is_err()).to_equal(true)
```

</details>

#### accepts equivalent array types declared at different source spans

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Retype the result array with different source spans and extract the loop
   - Expected: extract_canonical_collection_loop(block, 20, cl_registry()).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Retype the result array with different source spans and extract the loop")
var block = cl_block(13, 40, nil)
var result = block.value
val scalar = HirType(kind: HirTypeKind.Int(64, true), span: Span.at(8, 8, 3))
result.type_ = HirType(kind: HirTypeKind.Array(scalar, nil), span: Span.at(9, 9, 3))
block.value = result
expect(extract_canonical_collection_loop(block, 20, cl_registry()).is_ok()).to_equal(true)
```

</details>

<details>
<summary>Advanced: discovers one loop region at the block boundary</summary>

#### discovers one loop region at the block boundary

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect collection plans from a block expression that holds the canonical loop
   - Expected: result.plans.len() equals `1)  # oracle: one canonical loop region yields exactly one plan`
   - Expected: result.blockers.len() equals `0)  # oracle: a fully admitted region leaves no blocker`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Collect collection plans from a block expression that holds the canonical loop")
val block = cl_block(13, 40, nil)
val expr = HirExpr(kind: HirExprKind.Block(block), has_type_: true,
    type_: cl_type(true), span: Span.default())
val result = collect_collection_expr_plans_v1(expr, 20, cl_registry())
expect(result.plans.len()).to_equal(1)  # oracle: one canonical loop region yields exactly one plan
expect(result.blockers.len()).to_equal(0)  # oracle: a fully admitted region leaves no blocker
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `fc3de92321bcff48c9e8720a34872d69ca995e045ee7c48bada8a024bdba7e3a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `fc3de92321bcff48c9e8720a34872d69ca995e045ee7c48bada8a024bdba7e3a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `fc3de92321bcff48c9e8720a34872d69ca995e045ee7c48bada8a024bdba7e3a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/collection_plan_loop_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/collection_plan_loop_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/collection_plan_loop_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
