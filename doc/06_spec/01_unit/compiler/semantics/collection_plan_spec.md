# collection_plan_spec

> Executable spec of logical CollectionPlan validation for the compiler engineers

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_spec

Executable spec of logical CollectionPlan validation for the compiler engineers

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/collection_plan_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of logical CollectionPlan validation for the compiler engineers
who own `src/compiler/35.semantics/perf/collection_plan.spl` (REQ-007, the
logical CollectionPlan). The plan is a typed DAG of Source and operator nodes.
The spec pins which plans validate (backward-only references, canonical node
ids, a final output node, bound sources and operation symbols, structurally
equal types at distinct spans) and which missing rewrite proofs are reported as
explicit blockers (equality, alias, allocation, key type, profitability,
evidence receipt) instead of authorizing a transform.

## Operator workflow
Run `simple test test/01_unit/compiler/semantics/collection_plan_spec.spl`.
The plan_test_* helpers build nodes by hand with a populated output type, a
source expression for Source nodes, and an operation symbol for operators; the
negative scenarios clear exactly the field they test, and the positive controls
reject an implementation that reports every binding as missing.

## Compatibility and limitations
These unit scenarios do not prove production extraction, MIR lowering, backend
execution, callback semantics, or any NFR. The full CP-007 acceptance rows stay
in `doc/03_plan/sys_test/collection_planner.md` and are not closed here. Source
typing regressions (a node type that disagrees with its expression, an untyped
retained expression) were authored before the source fix; the loop-origin spec
covers the matching Bool-output regression.

## Verification guidance and troubleshooting
A failing structural scenario means a forward reference, wrong operator arity,
non-canonical node id, invalid root, missing binding, or disconnected node was
admitted, or a structurally equal type was refused. A failing blocker scenario
means a missing proof (key type, operation symbol, source binding, output type,
alias, profitability, evidence) was hidden, or a supplied binding was reported
as missing.

## Scenarios

### CollectionPlan structural contract

#### rejects a source output type that disagrees with its expression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject stale source output metadata
   - Expected: validate_collection_plan(plan_test_plan([source], 0)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Reject stale source output metadata")
var source = plan_test_node(0, CollectionPlanKind.Source, [])
source.output_type = Some(HirType(kind: HirTypeKind.Bool, span: Span.default()))
expect(validate_collection_plan(plan_test_plan([source], 0)).is_err()).to_equal(true)
```

</details>

#### rejects an untyped retained source expression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Require actual HIR typing rather than only a node output type
   - Expected: validate_collection_plan(plan_test_plan([source], 0)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Require actual HIR typing rather than only a node output type")
var source = plan_test_node(0, CollectionPlanKind.Source, [])
var expr = source.source_expr.unwrap()
expr.has_type_ = false
source.source_expr = Some(expr)
expect(validate_collection_plan(plan_test_plan([source], 0)).is_err()).to_equal(true)
```

</details>

#### accepts structurally equal source types at distinct spans

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ignore source locations while comparing type structure
   - Expected: validate_collection_plan(plan_test_plan([source], 0)).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Ignore source locations while comparing type structure")
var source = plan_test_node(0, CollectionPlanKind.Source, [])
var expr = source.source_expr.unwrap()
val first = HirType(kind: HirTypeKind.Int(64, true), span: Span.at(1, 2, 3))
expr.type_ = HirType(kind: HirTypeKind.Array(first, nil), span: Span.at(4, 5, 6))
source.source_expr = Some(expr)
val second = HirType(kind: HirTypeKind.Int(64, true), span: Span.at(7, 8, 9))
source.output_type = Some(HirType(kind: HirTypeKind.Array(second, nil), span: Span.at(10, 11, 12)))
expect(validate_collection_plan(plan_test_plan([source], 0)).is_ok()).to_equal(true)
```

</details>

#### accepts a source followed by a unary filter

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Validate a backward-only logical plan
   - Expected: validate_collection_plan(plan).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Validate a backward-only logical plan")
val plan = plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.Filter, [0])
], 1)
expect(validate_collection_plan(plan).is_ok()).to_equal(true)
```

</details>

#### rejects forward references and wrong operator arity

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Prevent cyclic and malformed plans before optimization
   - Expected: validate_collection_plan(forward).is_err() is true
   - Expected: validate_collection_plan(wrong_arity).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Prevent cyclic and malformed plans before optimization")
val forward = plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.Filter, [1])
], 1)
expect(validate_collection_plan(forward).is_err()).to_equal(true)
val wrong_arity = plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.JoinBy, [0])
], 1)
expect(validate_collection_plan(wrong_arity).is_err()).to_equal(true)
```

</details>

#### rejects invalid roots and noncanonical node identities

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Keep plan references stable for the later MIR planner
   - Expected: validate_collection_plan(plan_test_plan([source], 1)).is_err() is true
   - Expected: validate_collection_plan(plan_test_plan([wrong_id], 0)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Keep plan references stable for the later MIR planner")
val source = plan_test_node(0, CollectionPlanKind.Source, [])
expect(validate_collection_plan(plan_test_plan([source], 1)).is_err()).to_equal(true)
val wrong_id = plan_test_node(3, CollectionPlanKind.Source, [])
expect(validate_collection_plan(plan_test_plan([wrong_id], 0)).is_err()).to_equal(true)
```

</details>

#### rejects missing bindings and disconnected plan nodes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Require typed bindings and one path from each node to the output
   - Expected: validate_collection_plan(plan_test_plan([missing_source], 0)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Require typed bindings and one path from each node to the output")
var missing_source = plan_test_node(0, CollectionPlanKind.Source, [])
missing_source.source_expr = nil
expect(validate_collection_plan(plan_test_plan([missing_source], 0)).is_err()).to_equal(true)
var missing_operation = plan_test_node(1, CollectionPlanKind.Filter, [0])
missing_operation.operation_symbol_id = nil
expect(validate_collection_plan(plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []), missing_operation
], 1)).is_err()).to_equal(true)
expect(validate_collection_plan(plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.Source, []),
    plan_test_node(2, CollectionPlanKind.Filter, [0])
], 2)).is_err()).to_equal(true)
```

</details>

#### keeps missing typed keys visible while rejecting nonfinal outputs

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Retain unknown key evidence for explanation without authorizing a rewrite
   - Expected: validate_collection_plan(keyed).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Retain unknown key evidence for explanation without authorizing a rewrite")
val keyed = plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.DistinctBy, [0])
], 1)
expect(validate_collection_plan(keyed).is_ok()).to_equal(true)
expect(collection_plan_unproven_facts(keyed.nodes[1])).to_contain("key type")
expect(validate_collection_plan(plan_test_plan([
    plan_test_node(0, CollectionPlanKind.Source, []),
    plan_test_node(1, CollectionPlanKind.Filter, [0])
], 0)).is_err()).to_equal(true)
```

</details>

#### reports missing rewrite proofs without authorizing a transform

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Expose absent equality, alias, and profitability evidence


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Expose absent equality, alias, and profitability evidence")
var node = plan_test_node(0, CollectionPlanKind.Source, [])
node.output_type = nil
node.source_expr = nil
val missing = collection_plan_unproven_facts(node)
expect(missing).to_contain("equality")
expect(missing).to_contain("allocation")
expect(missing).to_contain("output type")
expect(missing).to_contain("source binding")
expect(missing).to_contain("alias")
expect(missing).to_contain("profitability")
expect(missing).to_contain("evidence receipt")
```

</details>

#### requires a typed key for equality planning

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Keep an index candidate blocked until its key type is resolved


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Keep an index candidate blocked until its key type is resolved")
var node = plan_test_node(1, CollectionPlanKind.IndexBy, [0])
node.operation_symbol_id = nil
expect(collection_plan_unproven_facts(node)).to_contain("key type")
expect(collection_plan_unproven_facts(node)).to_contain("operation symbol")
```

</details>

#### distinguishes existing typed bindings from absent rewrite proofs

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Keep provided source and operation bindings out of the missing-proof list


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Keep provided source and operation bindings out of the missing-proof list")
val source = plan_test_node(0, CollectionPlanKind.Source, [])
val source_missing = collection_plan_unproven_facts(source)
expect(source_missing.contains("output type")).to_be(false)
expect(source_missing.contains("source binding")).to_be(false)
expect(source_missing).to_contain("alias")
val operation = plan_test_node(1, CollectionPlanKind.IndexBy, [0])
val operation_missing = collection_plan_unproven_facts(operation)
expect(operation_missing.contains("operation symbol")).to_be(false)
expect(operation_missing).to_contain("key type")
```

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

- `REQ-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `3f94457176e81028aaee6ed4419e675ac02cae428c7a28bb37eb565a3d59086b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `3f94457176e81028aaee6ed4419e675ac02cae428c7a28bb37eb565a3d59086b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `3f94457176e81028aaee6ed4419e675ac02cae428c7a28bb37eb565a3d59086b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/collection_plan_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/collection_plan_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/collection_plan_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
