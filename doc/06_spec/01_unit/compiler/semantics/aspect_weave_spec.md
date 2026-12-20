# C3 static-weave codegen: forward advice on real `forward` join points

> Purpose: prove that `weave_forward_advice` (`src/compiler/35.semantics/aspect_weave.spl`)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# C3 static-weave codegen: forward advice on real `forward` join points

Purpose: prove that `weave_forward_advice` (`src/compiler/35.semantics/aspect_weave.spl`)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/aspect_weave_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: prove that `weave_forward_advice` (`src/compiler/35.semantics/aspect_weave.spl`)
actually rewrites a matched `forward` join point's forwarder body, and that
the advice call it inserts really EXECUTES, not just that the HIR shape
changed. It is the end-to-end proof for the codegen half of C3, on the same
real source path as validation (parser -> flat-AST bridge -> HIR lowering ->
`validate_aspect_contracts`).

Scope: weave claims from the aspect registry, the per-module claim rewrite,
replay of captured claims after a registry reset, join-point id
continuation, and idempotence. The incremental base-body weave is covered by
`aspect_weave_base_v1_spec.spl`.

Audience: compiler and tooling engineers who maintain aspect validation and
weaving, and reviewers who need evidence that a woven advice is reachable.

## Assumptions and preconditions

Every fixture has exactly one real logical `forward` join point:
`submit_view`'s whole body is one delegating call to `submit_impl`. That body
is a single tail EXPRESSION, which HIR keeps in `HirBlock.value` (behind the
`has` flag), not in `.stmts`; so an unwoven forwarder has 0 statements and
each woven advice prepends exactly 1.

The tripwire: the advice function's own body divides by zero. The
tree-walking interpreter turns that into a runtime error. If the weave fires,
running `main` raises (the advice really ran); if it does not fire, `main`
returns normally.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/semantics/aspect_weave_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/ui/perf/render_perf_redesign_plan_2026-08-06.md (section 3, C3)
Plan: doc/03_plan/compiler/forwarding/zero_cost_layers_c0_c5_staged_implementation_plan_2026-08-07.md (M5 = C3)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Compatibility and limitations

Unsupported: weaving any kind other than `forward` (for example
`scene_commit`, which is a real C3 kind but unmeasurable on this tree), and
weaving a selector that names no forwarder. Both are refused independently of
validation.

## Verification guidance and troubleshooting

Each example fails, not passes, under a wrong weaver:
- a no-op weaver: the woven count and the tripwire assertions fail;
- a loosened matcher: the wrong-kind and unmatched-selector examples trap or
  report a nonzero count;
- a non-idempotent weaver: the second-pass count and statement count fail.
If the tripwire does not fire after a reported weave, the inserted call is
mis-wired (wrong block, ordering or callee); inspect the woven body first.

Requirement id: REQ-COMPILER-SEMANTICS-001 (C3 static-weave codegen).

## Scenarios

### C3 static weave: captured claims and join-point identity

#### replays a real missing obligation without reinstalling another parse's registry

- Lower the matched fixture without @noalloc and capture its claims and validation
- Reset the registry, lower a different fixture, and replay the captured claims
- Observe the replay reports the same missing obligation and the live registry belongs to the new parse
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: original.len() equals `1)  # oracle: one advice, one missing obligation`
   - Expected: validate_aspect_claim_join_points_v1(ids, points, claims) equals `original`
   - Expected: validate_aspect_join_points_v1(ids, points).len() equals `0)  # oracle: the new registry has no forward advice for these points`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Lower the matched fixture without @noalloc and capture its claims and validation")
aspect_registry_reset()
val hir = wv_lower(SRC_MATCH.replace("@noalloc\n", ""), "wv_replay_missing.spl")
val modules = {"wv_probe": hir}
val ids = aspect_module_identity_index(modules)
val points = forward_join_points(modules)
val claims = aspect_contract_claims_v1()
val original = validate_aspect_join_points_v1(ids, points)
step("Reset the registry, lower a different fixture, and replay the captured claims")
aspect_registry_reset()
val next = wv_lower(SRC_WRONG_KIND, "wv_replay_next.spl")
step("Observe the replay reports the same missing obligation and the live registry belongs to the new parse")
expect(original.len()).to_equal(1)  # oracle: one advice, one missing obligation
expect(original[0]).to_contain("missing: @noalloc")
expect(validate_aspect_claim_join_points_v1(ids, points, claims)).to_equal(original)
expect(validate_aspect_join_points_v1(ids, points).len()).to_equal(0)  # oracle: the new registry has no forward advice for these points
expect(validate_aspect_contracts({"next": next})[0]).to_contain("UNMEASURED")
```

</details>

#### executes the same real weave from captured claims after the registry is reset

- Lower the matched fixture and capture its contracts and weave claims
- Reset the registry, rebuild the claims from the captured contracts, and weave
- Observe the rebuilt claim equals the original and the woven tripwire fires
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: original.len() equals `1)  # oracle: one forward advice matches one forwarder`
   - Expected: validate_aspect_claim_join_points_v1(ids, points, contracts).len() equals `0)  # oracle: all three obligations are declared`
   - Expected: claims.len() equals `1)  # oracle: the replay yields the same single claim`
   - Expected: claims[0].selector equals `original[0].selector`
   - Expected: count equals `1)  # oracle: exactly one function is named submit_view`
   - Expected: result.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Lower the matched fixture and capture its contracts and weave claims")
aspect_registry_reset()
val hir = wv_lower(SRC_MATCH, "wv_replay_weave.spl")
val ids = aspect_module_identity_index({"wv_probe": hir})
val points = forward_join_points({"wv_probe": hir})
val contracts = aspect_contract_claims_v1()
val original = aspect_forward_weave_claims_v1(ids, points)
step("Reset the registry, rebuild the claims from the captured contracts, and weave")
aspect_registry_reset()
val claims = aspect_forward_weave_contract_claims_v1(ids, points, contracts)
val (woven, count) = weave_forward_advice_claim_in_module_v1("wv_probe", hir, ids, claims[0])
val result = InterpreterBackendImpl.new().process_module(woven)
step("Observe the rebuilt claim equals the original and the woven tripwire fires")
expect(original.len()).to_equal(1)  # oracle: one forward advice matches one forwarder
expect(validate_aspect_claim_join_points_v1(ids, points, contracts).len()).to_equal(0)  # oracle: all three obligations are declared
expect(claims.len()).to_equal(1)  # oracle: the replay yields the same single claim
expect(claims[0].selector).to_equal(original[0].selector)
expect(count).to_equal(1)  # oracle: exactly one function is named submit_view
expect(result.is_err()).to_equal(true)
if result.is_err(): expect(result.unwrap_err().message).to_contain("division by zero")
```

</details>

#### continues the actual join-point ids across a one-module borrowed scan

- Scan one module for forward join points starting at id 9
- Observe two forwarders numbered consecutively from the given start
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: points.len() equals `2)  # oracle: submit_view and main both only delegate`
   - Expected: points[0].logical_join_point_id equals `9)  # oracle: the start id passed in`
   - Expected: points[1].logical_join_point_id equals `10)  # oracle: start id + 1`
   - Expected: points[0].source_symbol equals `submit_view`
   - Expected: points[1].source_symbol equals `main`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Scan one module for forward join points starting at id 9")
val hir = wv_lower(SRC_MATCH, "wv_join_ids.spl")
val points = forward_join_points_for_module_v1(hir, 9)
step("Observe two forwarders numbered consecutively from the given start")
expect(points.len()).to_equal(2)  # oracle: submit_view and main both only delegate
expect(points[0].logical_join_point_id).to_equal(9)  # oracle: the start id passed in
expect(points[1].logical_join_point_id).to_equal(10)  # oracle: start id + 1
expect(points[0].source_symbol).to_equal("submit_view")
expect(points[1].source_symbol).to_equal("main")
```

</details>

### C3 static weave: weaving and the execution tripwire

#### executes the actual advice after the shared one-module rewrite and preserves idempotence

- Validate and claim the matched fixture, then weave its one claim twice
- Observe one weave, a firing tripwire, and no second insertion
   - Exec capture: after_step
   - Evidence: execution result verified by 9 expected checks
   - Expected: validate_aspect_join_points_v1(ids, points).len() equals `0)  # oracle: all obligations are declared`
   - Expected: claims.len() equals `1)  # oracle: one forward advice matches one forwarder`
   - Expected: claims[0].selector equals `submit_view`
   - Expected: claims[0].advice_fn equals `trace_submit`
   - Expected: count equals `1)  # oracle: one forwarder named submit_view`
   - Expected: wv_submit_view_stmt_count({"wv_probe": woven}) equals `1)  # oracle: 0 unwoven statements + 1 advice call`
   - Expected: InterpreterBackendImpl.new().process_module(woven).is_err() is true
   - Expected: repeated_count equals `0)  # oracle: the body already starts with this advice`
   - Expected: wv_submit_view_stmt_count({"wv_probe": repeated}) equals `1)  # oracle: unchanged by the second pass`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Validate and claim the matched fixture, then weave its one claim twice")
val hir = wv_lower(SRC_MATCH, "wv_borrowed_exec.spl")
val modules = {"wv_probe": hir}
val ids = aspect_module_identity_index(modules)
val points = forward_join_points(modules)
val claims = aspect_forward_weave_claims_v1(ids, points)
val (woven, count) = weave_forward_advice_claim_in_module_v1("wv_probe", hir, ids, claims[0])
val (repeated, repeated_count) = weave_forward_advice_claim_in_module_v1("wv_probe", woven, ids, claims[0])
step("Observe one weave, a firing tripwire, and no second insertion")
expect(validate_aspect_join_points_v1(ids, points).len()).to_equal(0)  # oracle: all obligations are declared
expect(claims.len()).to_equal(1)  # oracle: one forward advice matches one forwarder
expect(claims[0].selector).to_equal("submit_view")
expect(claims[0].advice_fn).to_equal("trace_submit")
expect(count).to_equal(1)  # oracle: one forwarder named submit_view
expect(wv_submit_view_stmt_count({"wv_probe": woven})).to_equal(1)  # oracle: 0 unwoven statements + 1 advice call
expect(InterpreterBackendImpl.new().process_module(woven).is_err()).to_equal(true)
expect(repeated_count).to_equal(0)  # oracle: the body already starts with this advice
expect(wv_submit_view_stmt_count({"wv_probe": repeated})).to_equal(1)  # oracle: unchanged by the second pass
```

</details>

#### creates no forward weave recipe for an actual unmeasured kind

- Validate and claim the wrong-kind fixture
- Observe one diagnostic and no claim
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: validate_aspect_join_points_v1(ids, points).len() equals `1)  # oracle: the scene_commit advice is reported unmeasured`
   - Expected: aspect_forward_weave_claims_v1(ids, points).len() equals `0)  # oracle: only forward kinds are claimed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Validate and claim the wrong-kind fixture")
val hir = wv_lower(SRC_WRONG_KIND, "wv_borrowed_wrong_kind.spl")
val modules = {"wv_probe": hir}
val ids = aspect_module_identity_index(modules)
val points = forward_join_points(modules)
step("Observe one diagnostic and no claim")
expect(validate_aspect_join_points_v1(ids, points).len()).to_equal(1)  # oracle: the scene_commit advice is reported unmeasured
expect(aspect_forward_weave_claims_v1(ids, points).len()).to_equal(0)  # oracle: only forward kinds are claimed
```

</details>

#### validates clean and weaves exactly one forwarder for a real matched selector

- Validate the matched fixture through the driver's gate and weave it
- Observe a clean validation, one weave, and one prepended statement
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: diagnostics.len() equals `0)  # oracle: the fixture declares every obligation`
   - Expected: woven equals `1)  # oracle: one forwarder named submit_view`
   - Expected: wv_submit_view_stmt_count(modules) equals `1)  # oracle: 0 unwoven statements + 1 advice call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Validate the matched fixture through the driver's gate and weave it")
val hir = wv_lower(SRC_MATCH, "wv_match.spl")
val modules: Dict<text, HirModule> = {"wv_probe": hir}
val diagnostics = validate_aspect_contracts(modules)
val woven = weave_forward_advice(modules)
step("Observe a clean validation, one weave, and one prepended statement")
expect(diagnostics.len()).to_equal(0)  # oracle: the fixture declares every obligation
expect(woven).to_equal(1)  # oracle: one forwarder named submit_view
expect(wv_submit_view_stmt_count(modules)).to_equal(1)  # oracle: 0 unwoven statements + 1 advice call
```

</details>

#### the woven advice call actually EXECUTES: the tripwire fires

- Weave the matched fixture and run main in the interpreter
- Observe the run raises because the advice's division by zero really ran
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: woven equals `1)  # oracle: one forwarder named submit_view`
   - Expected: result.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Weave the matched fixture and run main in the interpreter")
val hir = wv_lower(SRC_MATCH, "wv_exec.spl")
val modules: Dict<text, HirModule> = {"wv_probe": hir}
val woven = weave_forward_advice(modules)
val result = InterpreterBackendImpl.new().process_module(modules["wv_probe"])
step("Observe the run raises because the advice's division by zero really ran")
expect(woven).to_equal(1)  # oracle: one forwarder named submit_view
expect(result.is_err()).to_equal(true)
```

</details>

#### does NOT weave, and the tripwire does NOT fire, on a wrong join-point kind

- Weave the wrong-kind fixture and run main in the interpreter
- Observe nothing is woven and main returns normally
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: woven equals `0)  # oracle: a scene_commit advice is never woven`
   - Expected: wv_submit_view_stmt_count(modules) equals `0)  # oracle: the unwoven forwarder keeps its tail expression only`
   - Expected: result.is_err() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Weave the wrong-kind fixture and run main in the interpreter")
val hir = wv_lower(SRC_WRONG_KIND, "wv_wrongkind.spl")
val modules: Dict<text, HirModule> = {"wv_probe": hir}
val woven = weave_forward_advice(modules)
val result = InterpreterBackendImpl.new().process_module(modules["wv_probe"])
step("Observe nothing is woven and main returns normally")
expect(woven).to_equal(0)  # oracle: a scene_commit advice is never woven
expect(wv_submit_view_stmt_count(modules)).to_equal(0)  # oracle: the unwoven forwarder keeps its tail expression only
expect(result.is_err()).to_equal(false)
```

</details>

#### does NOT weave, and the tripwire does NOT fire, on an unmatched selector

- Weave the unmatched-selector fixture and run main in the interpreter
- Observe nothing is woven and main returns normally
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: woven equals `0)  # oracle: no forwarder is named no_such_forwarder`
   - Expected: wv_submit_view_stmt_count(modules) equals `0)  # oracle: the unwoven forwarder keeps its tail expression only`
   - Expected: result.is_err() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Weave the unmatched-selector fixture and run main in the interpreter")
val hir = wv_lower(SRC_UNMATCHED_SELECTOR, "wv_nomatch.spl")
val modules: Dict<text, HirModule> = {"wv_probe": hir}
val woven = weave_forward_advice(modules)
val result = InterpreterBackendImpl.new().process_module(modules["wv_probe"])
step("Observe nothing is woven and main returns normally")
expect(woven).to_equal(0)  # oracle: no forwarder is named no_such_forwarder
expect(wv_submit_view_stmt_count(modules)).to_equal(0)  # oracle: the unwoven forwarder keeps its tail expression only
expect(result.is_err()).to_equal(false)
```

</details>

#### is idempotent: a second weave pass does not double-insert the advice call

- Run the registry-driven weave twice over the same modules
- Observe the second pass inserts nothing
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: first equals `1)  # oracle: one forwarder named submit_view`
   - Expected: second equals `0)  # oracle: the body already starts with this advice`
   - Expected: wv_submit_view_stmt_count(modules) equals `1)  # oracle: 0 unwoven statements + 1 advice call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMPILER-SEMANTICS-001
step("Run the registry-driven weave twice over the same modules")
val hir = wv_lower(SRC_MATCH, "wv_idempotent.spl")
val modules: Dict<text, HirModule> = {"wv_probe": hir}
val first = weave_forward_advice(modules)
val second = weave_forward_advice(modules)
step("Observe the second pass inserts nothing")
expect(first).to_equal(1)  # oracle: one forwarder named submit_view
expect(second).to_equal(0)  # oracle: the body already starts with this advice
expect(wv_submit_view_stmt_count(modules)).to_equal(1)  # oracle: 0 unwoven statements + 1 advice call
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

- `REQ-COMPILER-SEMANTICS-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `3b435a37242106580db5f90b8de273b4055debdc5f1ef99902ed3faf116bb964`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `3b435a37242106580db5f90b8de273b4055debdc5f1ef99902ed3faf116bb964`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `3b435a37242106580db5f90b8de273b4055debdc5f1ef99902ed3faf116bb964`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/semantics/aspect_weave_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/aspect_weave_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
