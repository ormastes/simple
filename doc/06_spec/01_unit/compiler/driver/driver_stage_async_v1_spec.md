# HIR, MIR and object stages as Futures, chained in one process

> Purpose: After parse, the remaining compile stages of the driver also hand

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# HIR, MIR and object stages as Futures, chained in one process

Purpose: After parse, the remaining compile stages of the driver also hand

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/driver_stage_async_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: After parse, the remaining compile stages of the driver also hand
their result back as a Future: HIR lowering, MIR lowering and object emission.
This manual states what each Future carries and that the callers which now
await them behave exactly as they did when they called the stages directly.
Audience: compiler-driver and build-runner engineers.

## What the reader can rely on
- `lower_hir_async()` carries the phase-3 verdict: true when the module was
  admitted to HIR, false when lowering or checking rejected it.
- `stage_lower_hir_check_v1()` awaits that Future: admitted sources continue
  (no stop result), rejected sources stop with the phase-3 failure result.
- `lower_mir_async()` carries the MIR stage's stop result, or none to continue;
  `emit_object_async()` carries the final compile result.
- `stage_mir_object_chain_async_v1()` requests object emission only after the
  MIR stage resolved without a stop result. `aot_compile()` awaits that chain.
- Oracle for "unchanged": the same stages called directly, in the same order,
  on a second driver built the same way, give the same result kind and the
  same diagnostics.

## Compatibility and limitations
Design step: section 19, row S1-2, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md.
Every stage is synchronous today, so each Future is resolved when returned.
The MIR and object scenarios use a driver whose object stage is refused by
the ownership policy, because the interpreter that runs this manual has no
code-generation backend; a real object is not emitted here.
Not exercised here: the MIR-shard export route of `aot_compile()`, because it
ends the process; and the driver's main phase-3 entry `stage_lower_hir`, which
still calls the stage directly.

## Scenarios

### HIR stage as a Future

#### when the module lowers and type-checks

#### the Future carries an admitted verdict and the check stage continues

- Parse the admitted fixture, then ask for the HIR verdict as a Future
   - Expected: verdict.is_ready() is true
   - Expected: await_now(verdict) is true
- Run the check stage on a second driver and on the direct phase-3 entry of a third
- Observe that both continue
   - Expected: awaited_stop.is_none() is true
   - Expected: stop_text(awaited_stop) equals `stop_text(direct.stage_lower_hir("check"))`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the admitted fixture, then ask for the HIR verdict as a Future")
var driver = parsed_driver(fixture("admitted_future", ADMITTED_SOURCE))
val verdict = driver.lower_hir_async()
expect(verdict.is_ready()).to_equal(true)
expect(await_now(verdict)).to_equal(true)
step("Run the check stage on a second driver and on the direct phase-3 entry of a third")
var awaited = parsed_driver(fixture("admitted_check", ADMITTED_SOURCE))
var direct = parsed_driver(fixture("admitted_direct", ADMITTED_SOURCE))
val awaited_stop = awaited.stage_lower_hir_check_v1()
step("Observe that both continue")
expect(awaited_stop.is_none()).to_equal(true)
expect(stop_text(awaited_stop)).to_equal(stop_text(direct.stage_lower_hir("check")))
```

</details>

#### when the module calls a function nobody declares

#### rejects it: the Future carries a rejected verdict and the check stage stops

- Parse the rejected fixture, then ask for the HIR verdict as a Future
   - Expected: await_now(driver.lower_hir_async()) is false
- Run the check stage on a second driver and the direct phase-3 entry on a third
- Observe the same stop result kind on both
   - Expected: awaited_stop.is_some() is true
   - Expected: result_kind(awaited_stop.unwrap()) equals `result_kind(direct_stop.unwrap())`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the rejected fixture, then ask for the HIR verdict as a Future")
var driver = parsed_driver(fixture("rejected_future", REJECTED_SOURCE))
expect(await_now(driver.lower_hir_async())).to_equal(false)
step("Run the check stage on a second driver and the direct phase-3 entry on a third")
var awaited = parsed_driver(fixture("rejected_check", REJECTED_SOURCE))
var direct = parsed_driver(fixture("rejected_direct", REJECTED_SOURCE))
val awaited_stop = awaited.stage_lower_hir_check_v1()
val direct_stop = direct.stage_lower_hir("check")
step("Observe the same stop result kind on both")
expect(awaited_stop.is_some()).to_equal(true)
expect(result_kind(awaited_stop.unwrap())).to_equal(result_kind(direct_stop.unwrap()))
```

</details>

### MIR and object stages as chained Futures

#### when no MIR-shard route is selected

#### aot_compile awaits the chain and returns what the direct stage calls return

- Clear every MIR-shard switch
- Run aot_compile on one fixture driver and the direct MIR-then-object calls on another
- Observe the same result kind and diagnostics
   - Expected: result_kind(awaited_result) equals `borrow`
   - Expected: result_text(awaited_result) equals `result_text(direct_result)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Clear every MIR-shard switch")
clear_shard_routes()
step("Run aot_compile on one fixture driver and the direct MIR-then-object calls on another")
var awaited = refused_aot_driver()
val awaited_result = awaited.aot_compile()
val direct_result = direct_mir_then_object(refused_aot_driver())
step("Observe the same result kind and diagnostics")
expect(result_kind(awaited_result)).to_equal("borrow")
expect(awaited_result.get_errors().join("\n")).to_contain(OWNERSHIP_POLICY_CODE)
expect(result_text(awaited_result)).to_equal(result_text(direct_result))
```

</details>

#### each stage Future is resolved and the chain carries the object stage result

- Ask a fixture driver for the MIR stage as a Future
   - Expected: mir.is_ready() is true
   - Expected: stop_text(await_now(mir)) equals `continue`
- Ask for the object stage, then for the whole chain on a second driver
   - Expected: chain.is_ready() is true
   - Expected: result_text(await_now(chain)) equals `result_text(object_result)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask a fixture driver for the MIR stage as a Future")
clear_shard_routes()
var staged = refused_aot_driver()
val mir = staged.lower_mir_async()
expect(mir.is_ready()).to_equal(true)
expect(stop_text(await_now(mir))).to_equal("continue")
step("Ask for the object stage, then for the whole chain on a second driver")
val object_result = await_now(staged.emit_object_async())
var chained = refused_aot_driver()
val chain = chained.stage_mir_object_chain_async_v1()
expect(chain.is_ready()).to_equal(true)
expect(result_text(await_now(chain))).to_equal(result_text(object_result))
```

</details>

#### when the MIR-shard worker route is selected without a ledger

#### fails with the worker diagnostic and never reaches the stage chain

- Select the shard worker route but leave its queue unset
   - Expected: result_kind(result) equals `codegen`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Select the shard worker route but leave its queue unset")
clear_shard_routes()
env_set(SHARD_WORKER_ENV, "0/1")
var driver = refused_aot_driver()
val result = driver.aot_compile()
clear_shard_routes()
expect(result_kind(result)).to_equal("codegen")
expect(result.get_errors().join("\n")).to_contain("MIR shard worker has no ledger")
```

</details>

#### when the MIR-shard link route is selected with a ledger that does not exist

#### fails with a codegen error from the link route

- Select the shard link route with a missing ledger path
   - Expected: result_kind(result) equals `codegen`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Select the shard link route with a missing ledger path")
clear_shard_routes()
env_set(SHARD_LINK_ENV, FIXTURE_DIR + "/no_such_ledger")
var driver = refused_aot_driver()
val result = driver.aot_compile()
clear_shard_routes()
expect(result_kind(result)).to_equal("codegen")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2bcd9ce916e3ae0b85dc2e4817d31624c6086ff420b95289e16819722b3c2c1b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2bcd9ce916e3ae0b85dc2e4817d31624c6086ff420b95289e16819722b3c2c1b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2bcd9ce916e3ae0b85dc2e4817d31624c6086ff420b95289e16819722b3c2c1b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/driver_stage_async_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/driver_stage_async_v1_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/driver_stage_async_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/driver_stage_async_v1_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/driver_stage_async_v1_spec.spl:127:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the Future carries an admitted verdict and the check stage continues' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_stage_async_v1_spec.spl:142:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects it: the Future carries a rejected verdict and the check stage stops' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_stage_async_v1_spec.spl:158:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'aot_compile awaits the chain and returns what the direct stage calls return' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/driver_stage_async_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/driver_stage_async_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, traceability, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
