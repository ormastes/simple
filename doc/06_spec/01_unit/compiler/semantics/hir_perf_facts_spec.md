# hir_perf_facts_spec

> Executable spec of the typed HIR collection performance-facts pass for the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# hir_perf_facts_spec

Executable spec of the typed HIR collection performance-facts pass for the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/hir_perf_facts_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the typed HIR collection performance-facts pass for the
semantic-analysis maintainers who own `src/compiler/semantics/perf_facts`.
Scope: resolved-lookup admission from a verified registry contract, loop
ancestry, fail-closed behavior for absent or unverified metadata, COLL002
linear-lookup findings, and traversal coverage of comprehensions and nested
method calls.
## Operator workflow
Run: ./src/compiler_rust/target/bootstrap/simple run
test/01_unit/compiler/semantics/hir_perf_facts_spec.spl — the pf_* helpers
build HIR functions with one `Array.contains` lookup and each scenario feeds
them to collect_hir_function_perf_facts against a fixture registry.
## Compatibility and limitations
HIR nodes are hand-built, so the spec pins the facts collector's contract,
not frontend resolution. The registry fixture pins one operation kind
(ContainsLookup) with signature `Array<T>.contains(T)->bool`.
## Verification guidance and troubleshooting
A failure means an unverified or absent registry row was admitted, a linear
lookup lost or gained a COLL002 finding, loop depth was miscounted, a small
literal domain was not suppressed, or traversal dropped a nested or
comprehension-owned call. Each scenario name names which contract broke.

## Scenarios

### typed HIR collection performance facts

<details>
<summary>Advanced: records one resolved linear lookup with loop ancestry</summary>

#### records one resolved linear lookup with loop ancestry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect facts for one contains lookup inside a for loop
   - Expected: facts.functions_scanned equals `1)  # oracle: the fixture is exactly one function`
   - Expected: facts.collection_ops.len() equals `1)  # oracle: the body holds exactly one method call`
   - Expected: facts.collection_ops[0].loop_depth equals `1)  # oracle: the lookup sits inside exactly one for loop`
   - Expected: facts.collection_ops[0].metadata_admitted is true
   - Expected: findings.len() equals `1)  # oracle: one linear lookup inside a loop is exactly one COLL002 violation`
   - Expected: findings[0].code equals `COLL002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-010 REQ-012 REQ-023 REQ-024
step("Collect facts for one contains lookup inside a for loop")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 30))), pf_registry(30, true))
expect(facts.functions_scanned).to_equal(1)  # oracle: the fixture is exactly one function
expect(facts.collection_ops.len()).to_equal(1)  # oracle: the body holds exactly one method call
expect(facts.collection_ops[0].loop_depth).to_equal(1)  # oracle: the lookup sits inside exactly one for loop
expect(facts.collection_ops[0].metadata_admitted).to_equal(true)
val findings = typed_coll002_linear_lookup_findings(facts)
expect(findings.len()).to_equal(1)  # oracle: one linear lookup inside a loop is exactly one COLL002 violation
expect(findings[0].code).to_equal("COLL002")
expect(findings[0].evidence).to_contain("lookup_cost=linear(receiver)")
```

</details>


</details>

#### fails closed when operation metadata is absent

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect facts against an empty registry
   - Expected: facts.unclassified_method_calls equals `1)  # oracle: the registry has no row for the call, so it must surface as unc... (full value in folded executable source)`
   - Expected: facts.collection_ops.len() equals `0)  # oracle: without a registry row nothing may be admitted`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: findings may only rest on admitted facts, so zero is the fail-c... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-023
step("Collect facts against an empty registry")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 31))),
    CollectionOperationRegistry.new("stdlib-cost-v1"))
expect(facts.unclassified_method_calls).to_equal(1)  # oracle: the registry has no row for the call, so it must surface as unclassified
expect(facts.collection_ops.len()).to_equal(0)  # oracle: without a registry row nothing may be admitted
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: findings may only rest on admitted facts, so zero is the fail-closed result
```

</details>

#### fails closed when registry metadata is not verified

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect facts against a registry row with no evidence receipt
   - Expected: facts.unclassified_method_calls equals `1)  # oracle: an unverified row is treated exactly like a missing one`
   - Expected: facts.collection_ops.len() equals `0)  # oracle: no admission without evidence, so the op list stays empty`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: no admitted op means no COLL002 finding may be produced`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-023
step("Collect facts against a registry row with no evidence receipt")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 32))), pf_registry(32, false))
expect(facts.unclassified_method_calls).to_equal(1)  # oracle: an unverified row is treated exactly like a missing one
expect(facts.collection_ops.len()).to_equal(0)  # oracle: no admission without evidence, so the op list stays empty
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: no admitted op means no COLL002 finding may be produced
```

</details>

#### does not infer a collection capability without a typed receiver

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask for the receiver kind of an expression with no type
   - Expected: false is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Ask for the receiver kind of an expression with no type")
val untyped = HirExpr(
    kind: HirExprKind.UnitLit, has_type_: false,
    type_: pf_unit_type(), span: pf_span(9))
match hir_perf_receiver_kind(untyped):
    case HirPerfReceiverKind.Unknown(reason):
        expect(reason).to_contain("unavailable")
    case _:
        expect(false).to_equal(true)
```

</details>

#### does not convert an unresolved method name into cost evidence

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect facts for a call whose method resolution failed
   - Expected: facts.unclassified_method_calls equals `1)  # oracle: even with a matching registry row, an unresolved call cannot be... (full value in folded executable source)`
   - Expected: facts.collection_ops.len() equals `0)  # oracle: unresolved names admit no operation facts`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: no admitted op, so no finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Collect facts for a call whose method resolution failed")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.Unresolved), pf_registry(30, true))
expect(facts.unclassified_method_calls).to_equal(1)  # oracle: even with a matching registry row, an unresolved call cannot be classified
expect(facts.collection_ops.len()).to_equal(0)  # oracle: unresolved names admit no operation facts
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: no admitted op, so no finding
```

</details>

#### suppresses an exact small literal iteration domain

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Iterate a one-element array literal and collect facts
   - Expected: hir_perf_iteration_is_fixed_small(literal) is true
   - Expected: facts.collection_ops[0].loop_depth equals `0)  # oracle: a literal iteration domain is fully enumerated, so it does not ... (full value in folded executable source)`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: a lookup in a known-small domain is not a linear-cost risk`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-024
step("Iterate a one-element array literal and collect facts")
val literal = pf_expr(HirExprKind.ArrayLit([
    pf_expr(HirExprKind.IntLit(1, nil), pf_array_type(), 10)
], nil), pf_array_type(), 10)
expect(hir_perf_iteration_is_fixed_small(literal)).to_equal(true)
val facts = collect_hir_function_perf_facts(
    pf_function_with_iter(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 30)), literal),
    pf_registry(30, true))
expect(facts.collection_ops[0].loop_depth).to_equal(0)  # oracle: a literal iteration domain is fully enumerated, so it does not count as loop ancestry
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: a lookup in a known-small domain is not a linear-cost risk
```

</details>

#### poisons duplicate registry symbols instead of overwriting them

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register the same symbol id twice and query the registry
   - Expected: registry.is_structurally_valid() is false
   - Expected: registry.lookup(40).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Register the same symbol id twice and query the registry")
var registry = pf_registry(40, true)
val duplicate = registry.summaries[40]
registry.register(duplicate)
expect(registry.is_structurally_valid()).to_equal(false)
expect(registry.lookup(40).?).to_equal(false)
```

</details>

#### recognizes contains in an unknown while domain without claiming coverage

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Put the contains lookup inside a while loop with an unknown domain
   - Expected: facts.unknown_execution_domains equals `1)  # oracle: a while loop over an unknown condition is exactly one unbounded... (full value in folded executable source)`
   - Expected: facts.coverage_complete is false
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `1)  # oracle: unlike the small-literal domain, an unbounded while is a real C... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Put the contains lookup inside a while loop with an unknown domain")
val body = HirBlock(
    stmts: [HirStmt(kind: HirStmtKind.Expr(pf_lookup(
        MethodResolution.InstanceMethod(
            SymbolId(id: 10), SymbolId(id: 30)))), span: pf_span(4))],
    has: false, value: pf_empty_expr(), span: pf_span(3))
val loop = pf_expr(HirExprKind.While(
    pf_expr(HirExprKind.BoolLit(true), pf_bool_type(), 2), body, nil),
    pf_unit_type(), 2)
val facts = collect_hir_function_perf_facts(
    pf_function_with_expr(loop), pf_registry(30, true))
expect(facts.unknown_execution_domains).to_equal(1)  # oracle: a while loop over an unknown condition is exactly one unbounded domain
expect(facts.coverage_complete).to_equal(false)
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(1)  # oracle: unlike the small-literal domain, an unbounded while is a real COLL002 risk
```

</details>

#### does not relabel a different linear lookup as COLL002

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register the lookup as a plain LinearLookup, not ContainsLookup
   - Expected: facts.collection_ops.len() equals `1)  # oracle: the call is still admitted once, under its true operation kind`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: COLL002 is reserved for contains-style lookups, so a LinearLook... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Register the lookup as a plain LinearLookup, not ContainsLookup")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 30))),
    pf_registry_operation(30, true, HirPerfOperationKind.LinearLookup))
expect(facts.collection_ops.len()).to_equal(1)  # oracle: the call is still admitted once, under its true operation kind
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: COLL002 is reserved for contains-style lookups, so a LinearLookup must not be relabeled
```

</details>

#### rejects a registry contract with the wrong explicit arity

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register ContainsLookup with zero explicit arguments
   - Expected: facts.collection_ops.len() equals `1)  # oracle: the call is admitted but flagged, not dropped`
   - Expected: facts.incomplete_ops equals `1)  # oracle: the arity mismatch makes exactly this one op incomplete`
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: an incomplete contract must not feed a COLL002 finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Register ContainsLookup with zero explicit arguments")
val facts = collect_hir_function_perf_facts(
    pf_function(MethodResolution.InstanceMethod(
        SymbolId(id: 10), SymbolId(id: 30))),
    pf_registry_contract(
        30, true, HirPerfOperationKind.ContainsLookup, 0))
expect(facts.collection_ops.len()).to_equal(1)  # oracle: the call is admitted but flagged, not dropped
expect(facts.incomplete_ops).to_equal(1)  # oracle: the arity mismatch makes exactly this one op incomplete
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: an incomplete contract must not feed a COLL002 finding
```

</details>

#### preserves parent receiver and argument preorder without counting wrappers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Nest lookups as parent, receiver, and argument and collect facts
   - Expected: facts.collection_ops.len() equals `3)  # oracle: parent plus receiver lookup plus argument lookup, with no synth... (full value in folded executable source)`
   - Expected: facts.collection_ops[0].method_name equals `parent_lookup`
   - Expected: facts.collection_ops[1].method_name equals `receiver_lookup`
   - Expected: facts.collection_ops[2].method_name equals `argument_lookup`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-024
step("Nest lookups as parent, receiver, and argument and collect facts")
val resolution = MethodResolution.InstanceMethod(
    SymbolId(id: 10), SymbolId(id: 30))
val leaf_receiver = pf_expr(
    HirExprKind.NamedVar(SymbolId(id: 71), "leaf"),
    pf_array_type(), 20)
val receiver_lookup = pf_named_lookup(
    leaf_receiver, "receiver_lookup", pf_array_type(),
    pf_expr(HirExprKind.IntLit(1, nil), pf_i64_type(), 21),
    resolution, 21)
val argument_lookup = pf_named_lookup(
    leaf_receiver, "argument_lookup", pf_bool_type(),
    pf_expr(HirExprKind.IntLit(2, nil), pf_i64_type(), 22),
    resolution, 22)
val parent_lookup = pf_named_lookup(
    receiver_lookup, "parent_lookup", pf_bool_type(),
    argument_lookup, resolution, 23)
val facts = collect_hir_function_perf_facts(
    pf_function_with_expr(parent_lookup), pf_registry(30, true))
expect(facts.collection_ops.len()).to_equal(3)  # oracle: parent plus receiver lookup plus argument lookup, with no synthetic wrapper ops
expect(facts.collection_ops[0].method_name).to_equal("parent_lookup")
expect(facts.collection_ops[1].method_name).to_equal("receiver_lookup")
expect(facts.collection_ops[2].method_name).to_equal("argument_lookup")
```

</details>

#### visits for and if expressions owned by comprehension clause kinds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Put two lookups into a comprehension's for and if clauses
   - Expected: facts.collection_ops.len() equals `2)  # oracle: one lookup per comprehension clause — the iter and the filter`
   - Expected: facts.collection_ops[0].method_name equals `iter_lookup`
   - Expected: facts.collection_ops[1].method_name equals `if_lookup`
   - Expected: facts.collection_ops[0].loop_depth equals `0)  # oracle: a comprehension clause is not itself an enclosing loop for its ... (full value in folded executable source)`
   - Expected: facts.collection_ops[1].loop_depth equals `0)  # oracle: the filter clause is likewise not loop ancestry for its own lookup`
   - Expected: facts.unknown_execution_domains equals `1)  # oracle: the comprehension's own iteration domain is not statically boun... (full value in folded executable source)`
   - Expected: facts.coverage_complete is false
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: clause lookups without proven loop ancestry stay outside COLL002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Put two lookups into a comprehension's for and if clauses")
val resolution = MethodResolution.InstanceMethod(
    SymbolId(id: 10), SymbolId(id: 30))
val leaf = pf_expr(
    HirExprKind.NamedVar(SymbolId(id: 70), "leaf"),
    pf_array_type(), 29)
val iter_lookup = pf_named_lookup(
    leaf, "iter_lookup", pf_array_type(),
    pf_expr(HirExprKind.IntLit(1, nil), pf_i64_type(), 30),
    resolution, 30)
val if_lookup = pf_named_lookup(
    leaf, "if_lookup", pf_bool_type(),
    pf_expr(HirExprKind.IntLit(2, nil), pf_i64_type(), 31),
    resolution, 31)
val comprehension = pf_expr(HirExprKind.Comprehension(
    HirComprehensionKind.List,
    pf_expr(HirExprKind.IntLit(9, nil), pf_i64_type(), 29),
    [HirCompClause(
        kind: HirCompClauseKind.For(SymbolId(id: 72), iter_lookup),
        span: pf_span(30)),
     HirCompClause(
        kind: HirCompClauseKind.If(if_lookup), span: pf_span(31))]),
    pf_array_type(), 29)
val facts = collect_hir_function_perf_facts(
    pf_function_with_expr(comprehension), pf_registry(30, true))
expect(facts.collection_ops.len()).to_equal(2)  # oracle: one lookup per comprehension clause — the iter and the filter
expect(facts.collection_ops[0].method_name).to_equal("iter_lookup")
expect(facts.collection_ops[1].method_name).to_equal("if_lookup")
expect(facts.collection_ops[0].loop_depth).to_equal(0)  # oracle: a comprehension clause is not itself an enclosing loop for its own iter expression
expect(facts.collection_ops[1].loop_depth).to_equal(0)  # oracle: the filter clause is likewise not loop ancestry for its own lookup
expect(facts.unknown_execution_domains).to_equal(1)  # oracle: the comprehension's own iteration domain is not statically bounded here, so one unknown domain
expect(facts.coverage_complete).to_equal(false)
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: clause lookups without proven loop ancestry stay outside COLL002
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-009`
- `REQ-010`
- `REQ-012`
- `REQ-023`
- `REQ-024`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7a20bfcd56e8d394772471bd11a2337d1fd90712b0f44fc280cb22c7a0cd2f95`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7a20bfcd56e8d394772471bd11a2337d1fd90712b0f44fc280cb22c7a0cd2f95`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7a20bfcd56e8d394772471bd11a2337d1fd90712b0f44fc280cb22c7a0cd2f95`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/hir_perf_facts_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/hir_perf_facts_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/hir_perf_facts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
