# One invoker interface for compile units: process or in-process

> Purpose: A per-file compile unit can run in a child process or inside the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# One invoker interface for compile units: process or in-process

Purpose: A per-file compile unit can run in a child process or inside the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/compile_invoker_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: A per-file compile unit can run in a child process or inside the
current process on a scheduler fiber. Callers must not care which: they are
written once against one interface, `CompileInvoker`. This manual states that
interface's contract, shows the in-process implementation `FiberInvoker`, and
shows the per-file worker loop giving the same verdict under either.
Audience: build-runner and compiler-driver engineers.

## What the reader can rely on
- `spawn(task)` returns a handle. An invoker that runs a unit to its end
  (the process lane) returns it Finished with the unit's exit code. The
  in-process `FiberInvoker` returns it Spawned: nothing has run yet.
- `compile_unit_fiber_step_v1` is the step of the fiber that carries a unit:
  it runs a Spawned unit in this process and ends the fiber.
- `await_unit(handle)` gives the unit's final state. A Spawned unit awaited by
  a synchronous caller runs at once; a Finished unit is not run again.
- `cancel(handle)` abandons a unit that has not run; it then never runs. A
  Finished unit keeps its result.
- `compile_unit_future_v1(handle)` is pending while the unit is Spawned and
  resolved once it finished or was cancelled.
- The per-file worker loop ends with the same exit code and seals the same
  ledger row under the in-process invoker as under a run-to-end invoker.

## Compatibility and limitations
Design step: section 19, row S2-1 (requirement R05, one invoker interface), of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md
(a handle is a value; the fiber that carries a unit is its only writer).
`CompileInvoker` is the per-file lane's existing worker role under its design
name, with spawn, await and cancel added; the process invoker of the native
build is unchanged. The unit body here is a stand-in that writes the ledger
rows a real unit writes. No in-process body for the native per-file lane
exists yet, because parser state is still per process.

## Scenarios

### Worker loop written once against the invoker interface

#### when the unit compiles its module

<details>
<summary>Advanced: the loop ends with the same exit code and sealed row under the in-process invoker</summary>

#### the loop ends with the same exit code and sealed row under the in-process invoker

- Run the worker loop with a run-to-end invoker
   - Expected: dir_create_all(process_root + "/hir") is true
   - Expected: dir_create_all(process_root + "/mir") is true
- Run the same loop with the in-process invoker and the same unit body
   - Expected: dir_create_all(fiber_root + "/hir") is true
   - Expected: dir_create_all(fiber_root + "/mir") is true
- Observe the same loop exit code and the same sealed status for the module
   - Expected: process_code equals `LOOP_OK`
   - Expected: fiber_code equals `process_code`
   - Expected: sealed_status(fiber_root + "/hir") equals `sealed_status(process_root + "/hir")`
   - Expected: sealed_status(fiber_root + "/hir") equals `PASS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the worker loop with a run-to-end invoker")
val process_root = fresh_dir("loop_process")
expect(dir_create_all(process_root + "/hir")).to_equal(true)
expect(dir_create_all(process_root + "/mir")).to_equal(true)
val process_code = native_file_unit_worker_loop_v1(
    RunToEndInvoker(hir_queue: process_root + "/hir", crash: false, log_path: ""),
    WORKER_OWNER, process_root + "/mir", process_root + "/hir")
step("Run the same loop with the in-process invoker and the same unit body")
val fiber_root = fresh_dir("loop_fiber")
expect(dir_create_all(fiber_root + "/hir")).to_equal(true)
expect(dir_create_all(fiber_root + "/mir")).to_equal(true)
val fiber_code = native_file_unit_worker_loop_v1(
    ledger_fiber_invoker(fiber_root + "/hir", false),
    WORKER_OWNER, fiber_root + "/mir", fiber_root + "/hir")
step("Observe the same loop exit code and the same sealed status for the module")
expect(process_code).to_equal(LOOP_OK)
expect(fiber_code).to_equal(process_code)
expect(sealed_status(fiber_root + "/hir")).to_equal(sealed_status(process_root + "/hir"))
expect(sealed_status(fiber_root + "/hir")).to_equal("PASS")
```

</details>


</details>

#### when the in-process unit crashes

#### fails the worker and records the crash, as it does for a crashed child

- Run the worker loop with an in-process unit that returns the crash code
   - Expected: dir_create_all(root + "/hir") is true
   - Expected: dir_create_all(root + "/mir") is true
   - Expected: code equals `LOOP_FAILED`
   - Expected: sealed_status(root + "/hir") equals `CRASH`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the worker loop with an in-process unit that returns the crash code")
val root = fresh_dir("loop_crash")
expect(dir_create_all(root + "/hir")).to_equal(true)
expect(dir_create_all(root + "/mir")).to_equal(true)
val code = native_file_unit_worker_loop_v1(ledger_fiber_invoker(root + "/hir", true),
    WORKER_OWNER, root + "/mir", root + "/hir")
expect(code).to_equal(LOOP_FAILED)
expect(sealed_status(root + "/hir")).to_equal("CRASH")
expect(native_file_worker_error_reason_read_v1(root + "/mir", WORKER_OWNER)).to_contain("unit exit={UNIT_CRASHED}")
```

</details>

### Unit handles

#### when a run-to-end invoker spawns a unit

#### the unit has run once and the handle is finished with its exit code

- Spawn a unit through an invoker that has only the run-to-end role
   - Expected: runs_of(log) equals `1)  # oracle: spawn ran the unit once`
   - Expected: state_name(handle.state) equals `finished:{STAND_IN_EXIT}`
- Awaiting the finished unit gives the same result without running it again
   - Expected: state_name(invoker.await_unit(handle)) equals `finished:{STAND_IN_EXIT}`
   - Expected: runs_of(log) equals `1)  # oracle: still one run`
   - Expected: compile_unit_future_v1(handle).is_ready() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn a unit through an invoker that has only the run-to-end role")
val log = fresh_dir("eager") + "/runs.log"
val invoker = RunToEndInvoker(hir_queue: "", crash: false, log_path: log)
val handle = invoker.spawn(stand_in_task())
expect(runs_of(log)).to_equal(1)  # oracle: spawn ran the unit once
expect(state_name(handle.state)).to_equal("finished:{STAND_IN_EXIT}")
step("Awaiting the finished unit gives the same result without running it again")
expect(state_name(invoker.await_unit(handle))).to_equal("finished:{STAND_IN_EXIT}")
expect(runs_of(log)).to_equal(1)  # oracle: still one run
expect(compile_unit_future_v1(handle).is_ready()).to_equal(true)
```

</details>

#### when the in-process invoker spawns a unit

#### nothing runs until the fiber that carries the unit is stepped

- Spawn a unit through the in-process invoker
   - Expected: state_name(handle.state) equals `spawned`
   - Expected: runs_of(log) equals `0)  # oracle: nothing has run`
   - Expected: compile_unit_future_v1(handle).is_ready() is false
- Admit one fiber for the unit and step it
- Observe that the unit ran once in this process and the fiber is done
   - Expected: stepped.step.kind equals `FIBER_STEP_DONE`
   - Expected: runs_of(log) equals `1)  # oracle: the step ran the unit once`
   - Expected: state_name(stepped.handle.state) equals `finished:{STAND_IN_EXIT}`
   - Expected: compile_unit_future_v1(stepped.handle).is_ready() is true
   - Expected: fiber_sched_all_done(sched) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn a unit through the in-process invoker")
val log = fresh_dir("deferred") + "/runs.log"
val invoker = logging_fiber_invoker(log)
val handle = invoker.spawn(stand_in_task())
expect(state_name(handle.state)).to_equal("spawned")
expect(runs_of(log)).to_equal(0)  # oracle: nothing has run
expect(compile_unit_future_v1(handle).is_ready()).to_equal(false)
step("Admit one fiber for the unit and step it")
var sched = fiber_sched_new([0], 100)
sched = fiber_sched_submit(sched, 10)
sched = fiber_sched_admit(sched)
val picked = fiber_sched_pick(sched, 0)
val stepped = compile_unit_fiber_step_v1(invoker, handle)
sched = fiber_sched_complete(picked.sched, 0, picked.fiber, stepped.step)
step("Observe that the unit ran once in this process and the fiber is done")
expect(stepped.step.kind).to_equal(FIBER_STEP_DONE)
expect(runs_of(log)).to_equal(1)  # oracle: the step ran the unit once
expect(state_name(stepped.handle.state)).to_equal("finished:{STAND_IN_EXIT}")
expect(compile_unit_future_v1(stepped.handle).is_ready()).to_equal(true)
expect(fiber_sched_all_done(sched)).to_equal(true)
```

</details>

#### a synchronous caller that awaits a spawned unit runs it at once

- Spawn through the in-process invoker, then await without a fiber
   - Expected: state_name(invoker.await_unit(handle)) equals `finished:{STAND_IN_EXIT}`
   - Expected: runs_of(log) equals `1)  # oracle: the await ran the unit once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn through the in-process invoker, then await without a fiber")
val log = fresh_dir("sync_await") + "/runs.log"
val invoker = logging_fiber_invoker(log)
val handle = invoker.spawn(stand_in_task())
expect(state_name(invoker.await_unit(handle))).to_equal("finished:{STAND_IN_EXIT}")
expect(runs_of(log)).to_equal(1)  # oracle: the await ran the unit once
```

</details>

#### when a spawned unit is cancelled before it runs

#### rejects running it: await and the fiber step both leave it cancelled

- Spawn through the in-process invoker and cancel
   - Expected: state_name(cancelled.state) equals `cancelled`
- Await it and step its fiber
   - Expected: state_name(invoker.await_unit(cancelled)) equals `cancelled`
   - Expected: state_name(stepped.handle.state) equals `cancelled`
   - Expected: stepped.step.kind equals `FIBER_STEP_DONE`
- Observe that the unit never ran and its Future is resolved
   - Expected: runs_of(log) equals `0)  # oracle: a cancelled unit never runs`
   - Expected: compile_unit_future_v1(cancelled).is_ready() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn through the in-process invoker and cancel")
val log = fresh_dir("cancel") + "/runs.log"
val invoker = logging_fiber_invoker(log)
val cancelled = invoker.cancel(invoker.spawn(stand_in_task()))
expect(state_name(cancelled.state)).to_equal("cancelled")
step("Await it and step its fiber")
expect(state_name(invoker.await_unit(cancelled))).to_equal("cancelled")
val stepped = compile_unit_fiber_step_v1(invoker, cancelled)
expect(state_name(stepped.handle.state)).to_equal("cancelled")
expect(stepped.step.kind).to_equal(FIBER_STEP_DONE)
step("Observe that the unit never ran and its Future is resolved")
expect(runs_of(log)).to_equal(0)  # oracle: a cancelled unit never runs
expect(compile_unit_future_v1(cancelled).is_ready()).to_equal(true)
```

</details>

#### when a finished unit is cancelled

#### fails to cancel: the unit keeps its result

- Spawn through a run-to-end invoker, then cancel the finished handle
   - Expected: state_name(kept.state) equals `finished:{STAND_IN_EXIT}`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn through a run-to-end invoker, then cancel the finished handle")
val log = fresh_dir("cancel_finished") + "/runs.log"
val invoker = RunToEndInvoker(hir_queue: "", crash: false, log_path: log)
val kept = invoker.cancel(invoker.spawn(stand_in_task()))
expect(state_name(kept.state)).to_equal("finished:{STAND_IN_EXIT}")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f13065783426fc871ec450ca522b41f15cf95e02bb70c0dcc52b3adfa7f6703b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f13065783426fc871ec450ca522b41f15cf95e02bb70c0dcc52b3adfa7f6703b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f13065783426fc871ec450ca522b41f15cf95e02bb70c0dcc52b3adfa7f6703b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/compile_invoker_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/compile_invoker_v1_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/compile_invoker_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/compile_invoker_v1_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/compile_invoker_v1_spec.spl:131:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the loop ends with the same exit code and sealed row under the in-process invoker' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/compile_invoker_v1_spec.spl:155:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'fails the worker and records the crash, as it does for a crashed child' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/compile_invoker_v1_spec.spl:169:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the unit has run once and the handle is finished with its exit code' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/compile_invoker_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/compile_invoker_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
