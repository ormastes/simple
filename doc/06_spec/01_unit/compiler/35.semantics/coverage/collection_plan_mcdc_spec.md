# collection_plan_mcdc_spec

> The logical CollectionPlan sits between typed HIR and MIR: an acyclic list of nodes

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_mcdc_spec

The logical CollectionPlan sits between typed HIR and MIR: an acyclic list of nodes

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The logical CollectionPlan sits between typed HIR and MIR: an acyclic list of nodes
with backward-only inputs, and a validator that refuses malformed plans and an
inventory of the proofs a node still lacks. Readers are planner authors who need each
structural refusal and each missing-proof label pinned.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.spl
## Compatibility and limitations
The validator is an evidence check, not an authorisation to rewrite; loop-origin
matching against a real original region is covered by the existing loop spec.
## Verification guidance and troubleshooting
A RED refusal scenario prints the validator message; the node index it names is the
first node that broke a rule.

## Scenarios

### Collection plan header and shape

#### accepts a source followed by a unary operator

- Validate the smallest connected plan
- Verify it is accepted


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Validate the smallest connected plan")
val verdict = validate_collection_plan(simple_plan())
step("Verify it is accepted")
expect(verdict.is_ok()).to_be(true)
```

</details>

#### refuses a plan with no function, no registry, no nodes, or a bad output reference

- Break the header one field at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break the header one field at a time")
var no_function = simple_plan()
no_function.function_symbol_id = -1
var no_registry = simple_plan()
no_registry.registry_version = ""
val empty = plan_of([], 0)
val negative_output = plan_of([node(0, CollectionPlanKind.Source, [])], -1)
val past_end = plan_of([node(0, CollectionPlanKind.Source, [])], 5)
val not_final = plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.Filter, [0])], 0)
step("Verify each message")
expect(why(no_function)).to_contain("valid function symbol")
expect(why(no_registry)).to_contain("registry version")
expect(why(empty)).to_contain("no nodes")
expect(why(negative_output)).to_contain("not a node")
expect(why(past_end)).to_contain("not a node")
expect(why(not_final)).to_contain("not the final node")
```

</details>

### Collection plan nodes

#### refuses a node with the wrong id, input count, output type or input reference

- Break one node field at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break one node field at a time")
val wrong_id = plan_of([node(3, CollectionPlanKind.Source, [])], 0)
val wrong_arity = plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.JoinBy, [0])], 1)
var no_type = node(1, CollectionPlanKind.Filter, [0])
no_type.output_type = None
val untyped = plan_of([node(0, CollectionPlanKind.Source, []), no_type], 1)
val forward = plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.Filter, [1])], 1)
val negative = plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.Filter, [-1])], 1)
step("Verify each message")
expect(why(wrong_id)).to_contain("differs from its position")
expect(why(wrong_arity)).to_contain("wrong input count")
expect(why(untyped)).to_contain("no output type")
expect(why(forward)).to_contain("forward, cyclic, or invalid input")
expect(why(negative)).to_contain("forward, cyclic, or invalid input")
```

</details>

#### demands the right input count for every two-input operator

- Offer one input to each operator that needs two and two to a unary one
- Verify the arity refusal for each


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer one input to each operator that needs two and two to a unary one")
val binary = [CollectionPlanKind.SemiJoinBy, CollectionPlanKind.AntiJoinBy, CollectionPlanKind.JoinBy,
    CollectionPlanKind.LeftJoinBy, CollectionPlanKind.IntersectBy, CollectionPlanKind.DifferenceBy,
    CollectionPlanKind.CartesianProduct, CollectionPlanKind.MergeBy]
step("Verify the arity refusal for each")
for kind in binary:
    expect(why(plan_of([node(0, CollectionPlanKind.Source, []), node(1, kind, [0])], 1))).to_contain("wrong input count")
expect(why(plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.Source, []),
    node(2, CollectionPlanKind.Filter, [0, 1])], 2))).to_contain("wrong input count")
```

</details>

#### refuses a malformed source node

- Break the source binding one way at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break the source binding one way at a time")
var no_expr = node(0, CollectionPlanKind.Source, [])
no_expr.source_expr = None
var with_symbol = node(0, CollectionPlanKind.Source, [])
with_symbol.operation_symbol_id = Some(5)
var with_args = node(0, CollectionPlanKind.Source, [])
with_args.call_arguments = [arg_placeholder()]
var untyped = node(0, CollectionPlanKind.Source, [])
var expr = untyped.source_expr.unwrap()
expr.has_type_ = false
untyped.source_expr = Some(expr)
var mismatched = node(0, CollectionPlanKind.Source, [])
mismatched.output_type = Some(HirType(kind: HirTypeKind.Bool, span: Span.default()))
step("Verify each message")
expect(why(plan_of([no_expr], 0))).to_contain("source has invalid binding")
expect(why(plan_of([with_symbol], 0))).to_contain("source has invalid binding")
expect(why(plan_of([with_args], 0))).to_contain("source has invalid binding")
expect(why(plan_of([untyped], 0))).to_contain("inconsistent type")
expect(why(plan_of([mismatched], 0))).to_contain("inconsistent type")
```

</details>

#### rechecks the literal element count of an exact-cardinality source

- Offer an array literal with two elements declared exact 2, exact 3, and a non-exact cardinality
- Verify only the mismatching count is refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer an array literal with two elements declared exact 2, exact 3, and a non-exact cardinality")
val unit = HirType(kind: HirTypeKind.Unit, span: Span.default())
val two = HirExpr(kind: HirExprKind.ArrayLit([unit_expr(), unit_expr()], None), has_type_: true, type_: unit, span: Span.default())
var matching = node(0, CollectionPlanKind.Source, [])
matching.source_expr = Some(two)
matching.facts.cardinality = HirPerfCardinality.Exact(2)
var mismatching = matching
mismatching.facts.cardinality = HirPerfCardinality.Exact(3)
var open = matching
open.facts.cardinality = HirPerfCardinality.SameAsReceiver
step("Verify only the mismatching count is refused")
expect(validate_collection_plan(plan_of([matching], 0)).is_ok()).to_be(true)
expect(why(plan_of([mismatching], 0))).to_contain("inconsistent literal cardinality")
expect(validate_collection_plan(plan_of([open], 0)).is_ok()).to_be(true)
```

</details>

#### refuses an operation with a retained source, both or neither binding, or a negative symbol

- Break the operation binding one way at a time
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break the operation binding one way at a time")
val source = node(0, CollectionPlanKind.Source, [])
var with_expr = node(1, CollectionPlanKind.Filter, [0])
with_expr.source_expr = source.source_expr
var neither = node(1, CollectionPlanKind.Filter, [0])
neither.operation_symbol_id = None
var negative = node(1, CollectionPlanKind.Filter, [0])
negative.operation_symbol_id = Some(-4)
step("Verify each message")
expect(why(plan_of([source, with_expr], 1))).to_contain("operation has invalid binding")
expect(why(plan_of([source, neither], 1))).to_contain("operation has invalid binding")
expect(why(plan_of([source, negative], 1))).to_contain("invalid symbol")
```

</details>

#### refuses a plan with an unused node

- Validate a plan with two sources of which the first is never used
- Verify the unused-node message


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Validate a plan with two sources of which the first is never used")
val unused = plan_of([node(0, CollectionPlanKind.Source, []), node(1, CollectionPlanKind.Source, []),
    node(2, CollectionPlanKind.Filter, [1])], 2)
step("Verify the unused-node message")
expect(why(unused)).to_contain("unused node")
```

</details>

### Collection plan evidence inventory

#### lists nothing for a fully proven node and every gap for an unproven one

- Inventory a proven filter node and a node with every proof withdrawn
- Verify the empty and the full inventory
   - Expected: proven.len() equals `0)  # oracle: every proof is present on the proven node`
   - Expected: missing equals `["effects", "cost", "cardinality", "allocation", "order", "uniqueness", "equa... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Inventory a proven filter node and a node with every proof withdrawn")
val proven = collection_plan_unproven_facts(node(1, CollectionPlanKind.Filter, [0]))
var bare = node(1, CollectionPlanKind.IndexBy, [0])
bare.facts = CollectionPlanFacts(
    effects: HirPerfEffectFacts(reads: false, writes: false, allocates: false, throws: false,
        suspends: false, observable: false, unknown: true),
    cost: HirPerfCostClass.Unknown("x"), cardinality: HirPerfCardinality.Unknown("x"),
    allocation: HirPerfAllocationClass.Unknown,
    order: CollectionPlanOrder.Unknown(reason: "x"), uniqueness: CollectionPlanUniqueness.Unknown(reason: "x"),
    equality_proven: false, alias_proven: false, callback_pure: false, escape_proven: false,
    profitability_proven: false, evidence_receipt: "")
bare.output_type = None
bare.operation_symbol_id = None
val missing = collection_plan_unproven_facts(bare)
step("Verify the empty and the full inventory")
expect(proven.len()).to_equal(0)  # oracle: every proof is present on the proven node
expect(missing).to_equal(["effects", "cost", "cardinality", "allocation", "order", "uniqueness", "equality",
    "output type", "operation symbol", "key type", "alias", "callback purity", "escape", "profitability", "evidence receipt"])
```

</details>

#### asks for a source binding on a source node and a key type only where the operator joins by key

- Inventory a source without an expression, and key-requiring operators with and without a key
- Verify each result
   - Expected: collection_plan_unproven_facts(no_expr) equals `["source binding"]`
   - Expected: collection_plan_unproven_facts(node(1, kind, [0])) equals `["key type"]`
   - Expected: collection_plan_unproven_facts(with_key).len() equals `0`
   - Expected: collection_plan_unproven_facts(node(1, CollectionPlanKind.SortBy, [0])).len() equals `0)  # oracle: sort needs no key type`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Inventory a source without an expression, and key-requiring operators with and without a key")
var no_expr = node(0, CollectionPlanKind.Source, [])
no_expr.source_expr = None
val keyed = [CollectionPlanKind.DistinctBy, CollectionPlanKind.IndexBy, CollectionPlanKind.GroupBy,
    CollectionPlanKind.SemiJoinBy, CollectionPlanKind.AntiJoinBy, CollectionPlanKind.JoinBy,
    CollectionPlanKind.LeftJoinBy, CollectionPlanKind.IntersectBy, CollectionPlanKind.DifferenceBy]
step("Verify each result")
expect(collection_plan_unproven_facts(no_expr)).to_equal(["source binding"])
for kind in keyed:
    expect(collection_plan_unproven_facts(node(1, kind, [0]))).to_equal(["key type"])
var with_key = node(1, CollectionPlanKind.JoinBy, [0])
with_key.key_type = Some(HirType(kind: HirTypeKind.Unit, span: Span.default()))
expect(collection_plan_unproven_facts(with_key).len()).to_equal(0)
expect(collection_plan_unproven_facts(node(1, CollectionPlanKind.SortBy, [0])).len()).to_equal(0)  # oracle: sort needs no key type
```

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

- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `d0b0f702b18e6795952f64509000c14928ae94c352c21af3b3c54809cb7fcb9c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `d0b0f702b18e6795952f64509000c14928ae94c352c21af3b3c54809cb7fcb9c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `d0b0f702b18e6795952f64509000c14928ae94c352c21af3b3c54809cb7fcb9c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
