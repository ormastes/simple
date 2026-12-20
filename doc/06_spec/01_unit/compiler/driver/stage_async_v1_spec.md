# Async compile-stage node: parse as a Future

> Purpose: A compile stage hands its result back as a Future, so stages of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async compile-stage node: parse as a Future

Purpose: A compile stage hands its result back as a Future, so stages of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/stage_async_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: A compile stage hands its result back as a Future, so stages of
different files can overlap inside one process. This manual states the contract
of the first such node, the parse stage, and of the adapter that lets a
scheduler fiber wait on any stage Future.
Audience: compiler-driver and build-runner engineers who schedule compile
stages on the fiber scheduler.

## What the reader can rely on
- `parse_async(source, path, module)` returns the same module the synchronous
  frontend parse returns. The frontend parse is synchronous today, so the
  Future is already resolved when it is returned.
- The synchronous reader (`FileReader.read_src`) awaits that Future; its result
  is unchanged.
- `future_fiber_step_v1(future, when_pending)` is the scheduler step of a fiber
  that waits on `future`: run again when the value is there, otherwise the
  caller-supplied pending step, normally a park on the token the producer
  wakes. A park without a positive token cannot strand the fiber: the
  scheduler keeps it runnable, so it re-polls.
- `await_polls(future, max_polls)` is the bounded wait under `await_now`: a
  Future nobody completes ends the wait still pending instead of hanging.

## Compatibility and limitations
Design step: section 19, row S1-1, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md
(design requirement R04, "stages are async tasks inside that process").
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md
(a Future is completed once by one producer; no lock).
Not covered here: the compiler driver default `compile_file` parse site is
not yet routed through `parse_async`. The park and wake scenarios drive the
real fiber scheduler with a Future the scenario completes itself, because no
parse producer resolves late yet.

## Scenarios

### Async parse stage

#### when a caller asks for the AST of a module

#### parse_async returns the module the synchronous parse returns

- Request the AST of the fixture module with parse_async
- Observe that the Future is already resolved
   - Expected: future.is_ready() is true
- Await it and compare with the synchronous frontend parse of the same source
   - Expected: got.name equals `want.name`
   - Expected: got.function_order.len() equals `FIXTURE_FUNCTION_COUNT`
   - Expected: got.function_order equals `want.function_order`
   - Expected: got.structs.has("P") equals `want.structs.has("P")`
   - Expected: got.structs.has("P") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Request the AST of the fixture module with parse_async")
val future = parse_async(FIXTURE_SOURCE, "virtual/stage_async_a.spl", "stage_async_a")
step("Observe that the Future is already resolved")
expect(future.is_ready()).to_equal(true)
step("Await it and compare with the synchronous frontend parse of the same source")
val got: ParserModule = await_now(future)
val want = sync_parse("virtual/stage_async_a.spl", "stage_async_a")
expect(got.name).to_equal(want.name)
expect(got.function_order.len()).to_equal(FIXTURE_FUNCTION_COUNT)
expect(got.function_order).to_equal(want.function_order)
expect(got.structs.has("P")).to_equal(want.structs.has("P"))
expect(got.structs.has("P")).to_equal(true)
```

</details>

#### the synchronous reader awaits the async parse and returns the same module

- Write the fixture module to disk
   - Expected: rt_dir_create_all(FIXTURE_DIR) is true
   - Expected: rt_file_write_text(source_path, FIXTURE_SOURCE) is true
- Read it through the synchronous FileReader
- Observe the parsed module with both fixture functions
   - Expected: parsed.is_some() is true
   - Expected: parsed.unwrap().function_order equals `["one", "two"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write the fixture module to disk")
expect(rt_dir_create_all(FIXTURE_DIR)).to_equal(true)
val source_path = FIXTURE_DIR + "/m.spl"
expect(rt_file_write_text(source_path, FIXTURE_SOURCE)).to_equal(true)
step("Read it through the synchronous FileReader")
val reader = file_source_reader_v1(FIXTURE_DIR + "/tldr")
val parsed = reader.read_src(source_path)
step("Observe the parsed module with both fixture functions")
expect(parsed.is_some()).to_equal(true)
expect(parsed.unwrap().function_order).to_equal(["one", "two"])
```

</details>

#### when the source file does not exist

#### the synchronous reader reports no module instead of parsing

- Read a path that was never written
   - Expected: reader.read_src(FIXTURE_DIR + "/missing.spl").is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read a path that was never written")
val reader = file_source_reader_v1(FIXTURE_DIR + "/tldr")
expect(reader.read_src(FIXTURE_DIR + "/missing.spl").is_none()).to_equal(true)
```

</details>

### Waiting on a stage Future from a fiber

#### when the stage result is not there yet

#### the fiber parks on its token and resumes once the producer publishes and wakes it

- Admit one fiber on a one-worker scheduler
- Run the fiber: its stage Future is pending, so it parks on the parse token
   - Expected: first.fiber equals `FIBER`
   - Expected: parked_step.kind equals `FIBER_STEP_PARK`
   - Expected: parked_step.token equals `PARSE_TOKEN`
   - Expected: fiber_sched_parked_count(sched) equals `1)  # oracle: the only fiber is parked`
   - Expected: fiber_sched_runnable_count(sched) equals `0)  # oracle: nothing else can run`
- The producer publishes the value once and wakes the token
   - Expected: future.complete(PUBLISHED_VALUE) is true
   - Expected: fiber_sched_runnable_count(sched) equals `1)  # oracle: the woken fiber is runnable again`
- Run the fiber again: the Future is ready, so it takes the value and finishes
   - Expected: second.fiber equals `FIBER`
   - Expected: future_fiber_step_v1(future, fiber_step_park(PARSE_TOKEN)).kind equals `FIBER_STEP_YIELD`
   - Expected: await_now(future) equals `PUBLISHED_VALUE`
   - Expected: fiber_sched_all_done(sched) is true
   - Expected: sched.error equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit one fiber on a one-worker scheduler")
var sched = fiber_sched_new(ONE_WORKER, BUDGET_BYTES)
sched = fiber_sched_submit(sched, FIBER_EST_BYTES)
sched = fiber_sched_admit(sched)
var future: Future<i64> = Future.pending()
step("Run the fiber: its stage Future is pending, so it parks on the parse token")
val first = fiber_sched_pick(sched, WORKER)
expect(first.fiber).to_equal(FIBER)
val parked_step = future_fiber_step_v1(future, fiber_step_park(PARSE_TOKEN))
expect(parked_step.kind).to_equal(FIBER_STEP_PARK)
expect(parked_step.token).to_equal(PARSE_TOKEN)
sched = fiber_sched_complete(first.sched, WORKER, FIBER, parked_step)
expect(fiber_sched_parked_count(sched)).to_equal(1)  # oracle: the only fiber is parked
expect(fiber_sched_runnable_count(sched)).to_equal(0)  # oracle: nothing else can run
step("The producer publishes the value once and wakes the token")
expect(future.complete(PUBLISHED_VALUE)).to_equal(true)
sched = fiber_sched_wake(sched, PARSE_TOKEN)
expect(fiber_sched_runnable_count(sched)).to_equal(1)  # oracle: the woken fiber is runnable again
step("Run the fiber again: the Future is ready, so it takes the value and finishes")
val second = fiber_sched_pick(sched, WORKER)
expect(second.fiber).to_equal(FIBER)
expect(future_fiber_step_v1(future, fiber_step_park(PARSE_TOKEN)).kind).to_equal(FIBER_STEP_YIELD)
expect(await_now(future)).to_equal(PUBLISHED_VALUE)
sched = fiber_sched_complete(second.sched, WORKER, FIBER, fiber_step_done())
expect(fiber_sched_all_done(sched)).to_equal(true)
expect(sched.error).to_equal("")
```

</details>

#### when the stage result is already there

#### the fiber does not park and runs again to take the value

- Ask for the step of a fiber whose stage Future is resolved
   - Expected: future_fiber_step_v1(ready, fiber_step_park(PARSE_TOKEN)).kind equals `FIBER_STEP_YIELD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask for the step of a fiber whose stage Future is resolved")
val ready: Future<i64> = Future.from_value(PUBLISHED_VALUE)
expect(future_fiber_step_v1(ready, fiber_step_park(PARSE_TOKEN)).kind).to_equal(FIBER_STEP_YIELD)
```

</details>

#### when the fiber has no token a producer could wake

#### rejects a park without a positive token: the fiber stays runnable and re-polls

- Admit one fiber and run it on a pending Future with a park step that carries no token
- Observe that the scheduler did not park it
   - Expected: fiber_sched_parked_count(sched) equals `0)  # oracle: no fiber is parked`
   - Expected: fiber_sched_runnable_count(sched) equals `1)  # oracle: the fiber is queued to run again`
   - Expected: sched.error equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit one fiber and run it on a pending Future with a park step that carries no token")
var sched = fiber_sched_new(ONE_WORKER, BUDGET_BYTES)
sched = fiber_sched_submit(sched, FIBER_EST_BYTES)
sched = fiber_sched_admit(sched)
val pending: Future<i64> = Future.pending()
val picked = fiber_sched_pick(sched, WORKER)
val no_token: i64 = 0
val tokenless = future_fiber_step_v1(pending, fiber_step_park(no_token))
sched = fiber_sched_complete(picked.sched, WORKER, FIBER, tokenless)
step("Observe that the scheduler did not park it")
expect(fiber_sched_parked_count(sched)).to_equal(0)  # oracle: no fiber is parked
expect(fiber_sched_runnable_count(sched)).to_equal(1)  # oracle: the fiber is queued to run again
expect(sched.error).to_equal("")
```

</details>

### Bounded synchronous wait

#### when nobody completes the Future

#### fails to resolve: the wait ends pending after the poll budget instead of hanging

- Wait on a Future that stays pending, with a small poll budget
   - Expected: poll_is_ready(await_polls(never, poll_budget)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Wait on a Future that stays pending, with a small poll budget")
val never: Future<i64> = Future.pending()
val poll_budget: i64 = 3
expect(poll_is_ready(await_polls(never, poll_budget))).to_equal(false)
```

</details>

#### when the Future is completed before the budget runs out

#### returns the published value

- Complete a pending Future, then wait on it
   - Expected: late.complete(PUBLISHED_VALUE) is true
   - Expected: poll_is_ready(got) is true
   - Expected: ready_value_or(got, NO_VALUE) equals `PUBLISHED_VALUE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Complete a pending Future, then wait on it")
var late: Future<i64> = Future.pending()
expect(late.complete(PUBLISHED_VALUE)).to_equal(true)
val poll_budget: i64 = 3
val got: Poll<i64> = await_polls(late, poll_budget)
expect(poll_is_ready(got)).to_equal(true)
expect(ready_value_or(got, NO_VALUE)).to_equal(PUBLISHED_VALUE)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `0e9bae0a03432303a76f90b5f0061ffb7ac88d734379e68aa0c58624f08ebfa2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `0e9bae0a03432303a76f90b5f0061ffb7ac88d734379e68aa0c58624f08ebfa2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `0e9bae0a03432303a76f90b5f0061ffb7ac88d734379e68aa0c58624f08ebfa2`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/stage_async_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/stage_async_v1_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/stage_async_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/stage_async_v1_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/stage_async_v1_spec.spl:82:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'parse_async returns the module the synchronous parse returns' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/stage_async_v1_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the synchronous reader awaits the async parse and returns the same module' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/stage_async_v1_spec.spl:111:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the synchronous reader reports no module instead of parsing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/stage_async_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/stage_async_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
