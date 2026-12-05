# Forward-advice weaving from an immutable base body

> Purpose: document and pin the incremental half of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Forward-advice weaving from an immutable base body

Purpose: document and pin the incremental half of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/aspect_weave_base_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin the incremental half of
`src/compiler/35.semantics/aspect_weave.spl`. A forwarder's pre-advice BASE
body is recorded once per join-point body digest; when a pointcut or the
advice list changes, the forwarder is rebuilt as base body plus the ordered
advice, so advice never stacks on an already-woven body. The same file turns
validated aspect contracts into weave claims and applies one claim to one
module; both filters are pinned here.

Scope: the base-body store, `aspect_weave_from_base_v1`,
`aspect_forward_weave_contract_claims_v1` and
`weave_forward_advice_claim_in_module_v1`. Registry-driven validation is
covered by `aspect_weave_spec.spl`.

Audience: compiler engineers working on the aspect cache
(P4 incremental weave) and reviewers checking that a reweave is idempotent.

## Assumptions and preconditions

The function is lowered from real source, and a join point is a pure
forwarder (its body only delegates). Contracts were already validated by the
aspect validator; this layer only filters them.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/semantics/aspect_weave_base_v1_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md (P4)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Compatibility and limitations

Unsupported: weaving into a function that is not a pure forwarder; such a
function (or a missing base) is returned unchanged and the existing path
owns it. Only `forward` join points in `static` mode are claimed.

## Verification guidance and troubleshooting

Each scenario compares statement counts against the unwoven forwarder: one
extra statement per advice. If a count grows on every reweave, advice is
stacking on a woven body: check that the base was recorded before the first
weave. Recovery is to drop the stored base and re-record it from the
lowered source.

Requirement ids: REQ-AOP-WEAVE-BASE-001 (reweave from base, no stacking),
REQ-AOP-WEAVE-BASE-002 (claim filtering), REQ-AOP-WEAVE-BASE-003 (per-module
claim application).

## Scenarios

### incremental forward weave: reweave from the base body

#### reweaves from the base body: advice edits never stack

- Record the forwarder's base body and weave one advice
- Change the advice list twice, each time reweaving the already-woven function from base
- Observe one statement per current advice, never accumulated
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: w1.body.stmts.len() equals `n0 + 1`
   - Expected: w2.body.stmts.len() equals `n0 + 2`
   - Expected: w3.body.stmts.len() equals `n0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-WEAVE-BASE-001
val base = base_view()
val n0 = base.body.stmts.len()
step("Record the forwarder's base body and weave one advice")
val store = aspect_weave_base_record_v1(aspect_weave_base_bodies_new_v1(), "d1", base.body)
val w1 = aspect_weave_from_base_v1(store, "d1", base, ["log_a"])
step("Change the advice list twice, each time reweaving the already-woven function from base")
val w2 = aspect_weave_from_base_v1(store, "d1", w1, ["log_b", "log_c"])
val w3 = aspect_weave_from_base_v1(store, "d1", w2, [])
step("Observe one statement per current advice, never accumulated")
expect(w1.body.stmts.len()).to_equal(n0 + 1)
expect(w2.body.stmts.len()).to_equal(n0 + 2)
expect(w3.body.stmts.len()).to_equal(n0)
```

</details>

#### keeps the first recorded base and leaves a function without a usable base unchanged

- Record a base, weave it, then try to record the woven body under the same digest
- Record a non-forwarder body as the base of another digest
- Observe the first base wins, a missing digest and a non-forwarder base change nothing
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: aspect_weave_from_base_v1(s2, "d1", base, []).body.stmts.len() equals `n0`
   - Expected: aspect_weave_from_base_v1(s2, "missing", woven, []).body.stmts.len() equals `n0 + 1`
   - Expected: aspect_weave_from_base_v1(s3, "d2", impl_fn, ["log_a"]).body.stmts.len() equals `impl_fn.body.stmts.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-WEAVE-BASE-001
val base = base_view()
val n0 = base.body.stmts.len()
step("Record a base, weave it, then try to record the woven body under the same digest")
val s1 = aspect_weave_base_record_v1(aspect_weave_base_bodies_new_v1(), "d1", base.body)
val woven = aspect_weave_from_base_v1(s1, "d1", base, ["log_a"])
val s2 = aspect_weave_base_record_v1(s1, "d1", woven.body)
step("Record a non-forwarder body as the base of another digest")
val impl_fn = named(lowered(), "submit_impl")
val s3 = aspect_weave_base_record_v1(s2, "d2", impl_fn.body)
step("Observe the first base wins, a missing digest and a non-forwarder base change nothing")
expect(aspect_weave_from_base_v1(s2, "d1", base, []).body.stmts.len()).to_equal(n0)
expect(aspect_weave_from_base_v1(s2, "missing", woven, []).body.stmts.len()).to_equal(n0 + 1)
expect(aspect_weave_from_base_v1(s3, "d2", impl_fn, ["log_a"]).body.stmts.len()).to_equal(impl_fn.body.stmts.len())
```

</details>

### incremental forward weave: claims and per-module application

#### claims only an in-scope static forward contract whose selector names a real forwarder

- Filter the valid contract together with one contract broken in each way
- Observe only the valid contract becomes a claim, and no contracts give no claims
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: claims.len() equals `1)  # oracle: the six broken contracts are each filtered out`
   - Expected: claims[0].advice_fn equals `log_a`
   - Expected: claims[0].selector equals `submit_view`
   - Expected: none.len() equals `0)  # oracle: no contracts were supplied`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-WEAVE-BASE-002
val scope = ids(["pkg/a.spl"])
val good = contract("pkg/a.spl", "log_a", "forward", "submit_view", "static")
step("Filter the valid contract together with one contract broken in each way")
val rejected = [
    contract("pkg/a.spl", "", "forward", "submit_view", "static"),
    contract("pkg/other.spl", "log_b", "forward", "submit_view", "static"),
    contract("pkg/a.spl", "log_c", "around", "submit_view", "static"),
    contract("pkg/a.spl", "log_d", "forward", "submit_view", "dynamic"),
    contract("pkg/a.spl", "log_e", "forward", "", "static"),
    contract("pkg/a.spl", "log_f", "forward", "no_such_fn", "static")]
val claims = aspect_forward_weave_contract_claims_v1(scope, forwards(), [good] + rejected)
val none = aspect_forward_weave_contract_claims_v1(scope, forwards(), [])
step("Observe only the valid contract becomes a claim, and no contracts give no claims")
expect(claims.len()).to_equal(1)  # oracle: the six broken contracts are each filtered out
expect(claims[0].advice_fn).to_equal("log_a")
expect(claims[0].selector).to_equal("submit_view")
expect(none.len()).to_equal(0)  # oracle: no contracts were supplied
```

</details>

#### applies a claim to the forwarders of an in-scope module only

- Apply the claim with the module out of scope, then in scope, then aimed at a non-forwarder
- Observe only the in-scope forwarder gains the advice
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: outside.1 equals `0)  # oracle: the module is not in scope`
   - Expected: inside.1 equals `1)  # oracle: exactly one function is named submit_view`
   - Expected: stmts_of(inside.0, "submit_view") equals `n_view + 1`
   - Expected: not_forwarder.1 equals `0)  # oracle: submit_impl computes, it does not forward`
   - Expected: stmts_of(not_forwarder.0, "submit_impl") equals `n_impl`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-WEAVE-BASE-003
val hir = lowered()
val n_view = stmts_of(hir, "submit_view")
val n_impl = stmts_of(hir, "submit_impl")
val on_view = AspectForwardWeaveClaimV1(registry_key: "k", selector: "submit_view", advice_fn: "log_a")
val on_impl = AspectForwardWeaveClaimV1(registry_key: "k", selector: "submit_impl", advice_fn: "log_a")
step("Apply the claim with the module out of scope, then in scope, then aimed at a non-forwarder")
val outside = weave_forward_advice_claim_in_module_v1("key", hir, ids(["other"]), on_view)
val inside = weave_forward_advice_claim_in_module_v1("key", hir, ids(["key"]), on_view)
val not_forwarder = weave_forward_advice_claim_in_module_v1("key", hir, ids(["key"]), on_impl)
step("Observe only the in-scope forwarder gains the advice")
expect(outside.1).to_equal(0)  # oracle: the module is not in scope
expect(inside.1).to_equal(1)  # oracle: exactly one function is named submit_view
expect(stmts_of(inside.0, "submit_view")).to_equal(n_view + 1)
expect(not_forwarder.1).to_equal(0)  # oracle: submit_impl computes, it does not forward
expect(stmts_of(not_forwarder.0, "submit_impl")).to_equal(n_impl)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-AOP-WEAVE-BASE-001`
- `REQ-AOP-WEAVE-BASE-002`
- `REQ-AOP-WEAVE-BASE-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ea7f68f7f6fc420efa919a8bf45da1db5cabe4899a552b28e8e5f1225b2db2cc`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ea7f68f7f6fc420efa919a8bf45da1db5cabe4899a552b28e8e5f1225b2db2cc`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ea7f68f7f6fc420efa919a8bf45da1db5cabe4899a552b28e8e5f1225b2db2cc`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/semantics/aspect_weave_base_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/aspect_weave_base_v1_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
