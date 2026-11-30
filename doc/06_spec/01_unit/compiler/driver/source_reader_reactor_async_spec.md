# Async source and TLDR reads over the fiber IO reactor

> Purpose: A compile fiber must not block a worker while a source file or its

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async source and TLDR reads over the fiber IO reactor

Purpose: A compile fiber must not block a worker while a source file or its

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/source_reader_reactor_async_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: A compile fiber must not block a worker while a source file or its
TLDR companion is read from disk. This manual states the contract of the async
twins of the SourceReader reads that issue their IO through the fiber IO
reactor, and of the fiber step that parks on that IO.
Audience: compiler-driver and build-runner engineers who drive compile fibers.

## What the reader can rely on
- A whole-file read is submitted with `reactor_text_read_begin_v1`, advanced
  with `reactor_text_read_advance_v1` after each reactor pump, and exposes its
  outcome as a Future: pending while IO is in flight, then the file text or the
  reason the file could not be read.
- `reactor_read_src_async_v1` gives the module the synchronous reader gives;
  a source that cannot be read gives no module.
- `reactor_read_tldr_async_v1` gives the TLDR text the synchronous reader
  gives: the companion text when it is fresh for the source, empty text when
  the source or the companion is missing or the companion is stale. The source
  and the companion are in flight together.
- A fiber waiting on a read parks on the IO operation in flight and yields once
  the read is done.
- `read_tldr_async` on a reader with no async backing resolves at once with the
  synchronous result.
- Oracle: the synchronous `FileReader` over the same files.

## Compatibility and limitations
Design step: section 19, row S1-3, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md.
The synchronous reader is unchanged and stays the default; no compile path
uses the reactor reads yet. The file size is still taken with one synchronous
stat before the read is submitted, as the file fiber does. The fault scenarios
hand the read a reactor value whose handle or completion record the scenario
set itself, because a real disk does not fail on request.

## Scenarios

### Whole-file read over the reactor

#### when the file exists

#### the read is pending until its IO completes, then carries the file text

- Write the fixture and submit its read
- Observe that the outcome is pending and a waiting fiber parks on the open operation
   - Expected: reactor_text_read_future_v1(begun.read).is_ready() is false
   - Expected: stage_name(begun.read.stage) equals `opening`
   - Expected: parked.kind equals `FIBER_STEP_PARK`
   - Expected: parked.token equals `begun.read.op`
- Advancing before any completion arrived changes nothing
   - Expected: stage_name(early.read.stage) equals `opening`
- Pump and advance until the read is done
- Observe the text the synchronous read returns, and that the fiber no longer parks
   - Expected: text_or_error(await_now(reactor_text_read_future_v1(done))) equals `"ok:" + file_read(path)`
   - Expected: reactor_text_read_fiber_step_v1(done).kind equals `FIBER_STEP_YIELD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write the fixture and submit its read")
val path = write_fixture("whole", FIXTURE_SOURCE)
val begun = reactor_text_read_begin_v1(fiber_io_new(QUEUE_DEPTH), path)
step("Observe that the outcome is pending and a waiting fiber parks on the open operation")
expect(reactor_text_read_future_v1(begun.read).is_ready()).to_equal(false)
expect(stage_name(begun.read.stage)).to_equal("opening")
val parked = reactor_text_read_fiber_step_v1(begun.read)
expect(parked.kind).to_equal(FIBER_STEP_PARK)
expect(parked.token).to_equal(begun.read.op)
step("Advancing before any completion arrived changes nothing")
val early = reactor_text_read_advance_v1(begun.reactor, begun.read)
expect(stage_name(early.read.stage)).to_equal("opening")
step("Pump and advance until the read is done")
val done = drive_text_read(early.reactor, early.read)
step("Observe the text the synchronous read returns, and that the fiber no longer parks")
expect(text_or_error(await_now(reactor_text_read_future_v1(done)))).to_equal("ok:" + file_read(path))
expect(reactor_text_read_fiber_step_v1(done).kind).to_equal(FIBER_STEP_YIELD)
```

</details>

#### a read waiting for its data stays in the reading stage until the data arrives

- Submit a read and take only the open completion
   - Expected: stage_name(opened.read.stage) equals `reading`
- Advance against a reactor that has recorded no completion for the data read
   - Expected: stage_name(waiting.read.stage) equals `reading`
- Finish the read on its own reactor
   - Expected: text_or_error(await_now(reactor_text_read_future_v1(done))) equals `"ok:" + FIXTURE_SOURCE`
- Advancing a finished read changes nothing
   - Expected: stage_name(again.read.stage) equals `done`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Submit a read and take only the open completion")
val path = write_fixture("staged", FIXTURE_SOURCE)
val begun = reactor_text_read_begin_v1(fiber_io_new(QUEUE_DEPTH), path)
val opened = reactor_text_read_advance_v1(
    fiber_io_pump(begun.reactor, idle_sched(), PUMP_WAIT_MS).reactor, begun.read)
expect(stage_name(opened.read.stage)).to_equal("reading")
step("Advance against a reactor that has recorded no completion for the data read")
val waiting = reactor_text_read_advance_v1(fiber_io_new(QUEUE_DEPTH), opened.read)
expect(stage_name(waiting.read.stage)).to_equal("reading")
fiber_io_close(waiting.reactor)
step("Finish the read on its own reactor")
val done = drive_text_read(opened.reactor, opened.read)
expect(text_or_error(await_now(reactor_text_read_future_v1(done)))).to_equal("ok:" + FIXTURE_SOURCE)
step("Advancing a finished read changes nothing")
val again = reactor_text_read_advance_v1(fiber_io_new(QUEUE_DEPTH), done)
expect(stage_name(again.read.stage)).to_equal("done")
fiber_io_close(again.reactor)
```

</details>

#### when the file does not exist

#### fails with the open error instead of hanging

- Submit the read of a path that was never written and drive it


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Submit the read of a path that was never written and drive it")
expect(read_whole_file(FIXTURE_DIR + "/never_written.spl")).to_start_with("err:open failed")
```

</details>

#### when the file is empty

#### carries empty text, as the synchronous read does

- Write an empty file and drive its read
   - Expected: read_whole_file(path) equals `"ok:" + file_read(path)`
   - Expected: read_whole_file(path) equals `ok:`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write an empty file and drive its read")
val path = write_fixture("empty", "")
expect(read_whole_file(path)).to_equal("ok:" + file_read(path))
expect(read_whole_file(path)).to_equal("ok:")
```

</details>

#### when the reactor refuses a submission

#### rejects the read at once when the open cannot be submitted

- Submit a read through a reactor no completion driver owns


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Submit a read through a reactor no completion driver owns")
val no_driver = FiberIoReactorV1(handle: NO_DRIVER_HANDLE, in_flight: 0, done_ops: [], done_results: [], done_data: [], error: "")
val begun = reactor_text_read_begin_v1(no_driver, FIXTURE_DIR + "/whole.spl")
expect(text_or_error(await_now(reactor_text_read_future_v1(begun.read)))).to_start_with("err:open submit failed")
```

</details>

#### fails the read when the data read cannot be submitted after a good open

- Open the fixture on a working reactor
- Advance with the same completions on a reactor no completion driver owns


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open the fixture on a working reactor")
val path = write_fixture("refused", FIXTURE_SOURCE)
val begun = reactor_text_read_begin_v1(fiber_io_new(QUEUE_DEPTH), path)
val pumped = fiber_io_pump(begun.reactor, idle_sched(), PUMP_WAIT_MS).reactor
step("Advance with the same completions on a reactor no completion driver owns")
val no_driver = FiberIoReactorV1(handle: NO_DRIVER_HANDLE, in_flight: 0,
    done_ops: pumped.done_ops, done_results: pumped.done_results, done_data: pumped.done_data, error: "")
val refused = reactor_text_read_advance_v1(no_driver, begun.read)
fiber_io_close(pumped)
expect(text_or_error(await_now(reactor_text_read_future_v1(refused.read)))).to_start_with("err:read submit failed")
```

</details>

#### when the data read completes with an error

#### fails the read with the reported result

- Hand a read in its reading stage a completion that reports an error result


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Hand a read in its reading stage a completion that reports an error result")
val live = fiber_io_new(QUEUE_DEPTH)
val failing = FiberIoReactorV1(handle: live.handle, in_flight: 0,
    done_ops: [SOURCE_OP], done_results: [READ_ERROR_RESULT], done_data: [""], error: "")
val failed = reactor_text_read_advance_v1(failing, read_in_flight(SOURCE_OP))
fiber_io_close(live)
expect(text_or_error(await_now(reactor_text_read_future_v1(failed.read)))).to_start_with("err:read failed ({READ_ERROR_RESULT})")
```

</details>

### Async source read over the reactor

#### when the source exists

#### is pending until the text arrives, then gives the module the synchronous reader gives

- Write the fixture and submit its source read
   - Expected: reactor_read_src_async_v1(begun.read).is_ready() is false
- Drive a second read of the same source to completion
- Compare with the synchronous reader
   - Expected: parsed.is_some() is true
   - Expected: parsed.unwrap().function_order equals `want.unwrap().function_order`
   - Expected: parsed.unwrap().function_order equals `["one", "two"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write the fixture and submit its source read")
val path = write_fixture("module", FIXTURE_SOURCE)
val begun = reactor_read_src_begin_v1(fiber_io_new(QUEUE_DEPTH), path)
expect(reactor_read_src_async_v1(begun.read).is_ready()).to_equal(false)
fiber_io_close(begun.reactor)
step("Drive a second read of the same source to completion")
val parsed = await_now(reactor_read_src_async_v1(drive_src_read(path)))
step("Compare with the synchronous reader")
val want = file_source_reader_v1(TLDR_ROOT).read_src(path)
expect(parsed.is_some()).to_equal(true)
expect(parsed.unwrap().function_order).to_equal(want.unwrap().function_order)
expect(parsed.unwrap().function_order).to_equal(["one", "two"])
```

</details>

#### when the source does not exist

#### fails to produce a module, as the synchronous reader does

- Drive the source read of a path that was never written
   - Expected: parsed.is_none() is true
   - Expected: file_source_reader_v1(TLDR_ROOT).read_src(missing).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Drive the source read of a path that was never written")
val missing = FIXTURE_DIR + "/never_written.spl"
val parsed = await_now(reactor_read_src_async_v1(drive_src_read(missing)))
expect(parsed.is_none()).to_equal(true)
expect(file_source_reader_v1(TLDR_ROOT).read_src(missing).is_none()).to_equal(true)
```

</details>

### Async TLDR read over the reactor

#### when the companion is fresh for the source

#### gives the companion text the synchronous reader gives

- Write the fixture and publish a companion rendered for it
- Read the TLDR over the reactor and through the synchronous reader
- Observe the published companion text on both
   - Expected: got equals `file_read(companion_path)`
   - Expected: got equals `reader.read_tldr(path)`
- The reader's own async twin resolves at once with the same text
   - Expected: twin.is_ready() is true
   - Expected: await_now(twin) equals `got`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write the fixture and publish a companion rendered for it")
val path = write_fixture("fresh", FIXTURE_SOURCE)
val companion_path = write_companion(path, FIXTURE_SOURCE)
step("Read the TLDR over the reactor and through the synchronous reader")
val reader = file_source_reader_v1(TLDR_ROOT)
val got = read_tldr_over_reactor(path)
step("Observe the published companion text on both")
expect(got).to_equal(file_read(companion_path))
expect(got).to_equal(reader.read_tldr(path))
step("The reader's own async twin resolves at once with the same text")
val twin = reader.read_tldr_async(path)
expect(twin.is_ready()).to_equal(true)
expect(await_now(twin)).to_equal(got)
```

</details>

#### when the source changed after the companion was published

#### rejects the stale companion and gives empty text

- Publish a companion for the original source, then write the edited source
   - Expected: read_tldr_over_reactor(path) equals ``
   - Expected: file_source_reader_v1(TLDR_ROOT).read_tldr(path) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish a companion for the original source, then write the edited source")
val path = write_fixture("stale", EDITED_SOURCE)
val _companion = write_companion(path, FIXTURE_SOURCE)
expect(read_tldr_over_reactor(path)).to_equal("")
expect(file_source_reader_v1(TLDR_ROOT).read_tldr(path)).to_equal("")
```

</details>

#### when the companion was never published

#### fails to find it and gives empty text

- Write a source with no companion
   - Expected: read_tldr_over_reactor(path) equals ``
   - Expected: file_source_reader_v1(TLDR_ROOT).read_tldr(path) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a source with no companion")
val path = write_fixture("no_companion", FIXTURE_SOURCE)
expect(read_tldr_over_reactor(path)).to_equal("")
expect(file_source_reader_v1(TLDR_ROOT).read_tldr(path)).to_equal("")
```

</details>

#### when the source does not exist

#### fails to read it and gives empty text

- Read the TLDR of a path that was never written
   - Expected: read_tldr_over_reactor(missing) equals ``
   - Expected: file_source_reader_v1(TLDR_ROOT).read_tldr(missing) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the TLDR of a path that was never written")
val missing = FIXTURE_DIR + "/never_written.spl"
expect(read_tldr_over_reactor(missing)).to_equal("")
expect(file_source_reader_v1(TLDR_ROOT).read_tldr(missing)).to_equal("")
```

</details>

#### when only one of the two reads has arrived

#### stays pending and parks the fiber on the read still in flight

- Source in flight: the result is pending and the fiber parks on the source operation
   - Expected: reactor_read_tldr_async_v1(both_in_flight).is_ready() is false
   - Expected: reactor_read_tldr_fiber_step_v1(both_in_flight).token equals `SOURCE_OP`
- Source done, companion in flight: still pending, and the fiber parks on the companion operation
   - Expected: reactor_read_tldr_async_v1(companion_in_flight).is_ready() is false
   - Expected: parked.kind equals `FIBER_STEP_PARK`
   - Expected: parked.token equals `COMPANION_OP`
- Both done: the result is resolved and the fiber yields
   - Expected: reactor_read_tldr_async_v1(both_done).is_ready() is true
   - Expected: reactor_read_tldr_fiber_step_v1(both_done).kind equals `FIBER_STEP_YIELD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Source in flight: the result is pending and the fiber parks on the source operation")
val both_in_flight = ReactorTldrReadV1(source: read_in_flight(SOURCE_OP), companion: read_in_flight(COMPANION_OP))
expect(reactor_read_tldr_async_v1(both_in_flight).is_ready()).to_equal(false)
expect(reactor_read_tldr_fiber_step_v1(both_in_flight).token).to_equal(SOURCE_OP)
step("Source done, companion in flight: still pending, and the fiber parks on the companion operation")
val companion_in_flight = ReactorTldrReadV1(source: read_done(FIXTURE_SOURCE), companion: read_in_flight(COMPANION_OP))
expect(reactor_read_tldr_async_v1(companion_in_flight).is_ready()).to_equal(false)
val parked = reactor_read_tldr_fiber_step_v1(companion_in_flight)
expect(parked.kind).to_equal(FIBER_STEP_PARK)
expect(parked.token).to_equal(COMPANION_OP)
step("Both done: the result is resolved and the fiber yields")
val both_done = ReactorTldrReadV1(source: read_done(FIXTURE_SOURCE), companion: read_done(""))
expect(reactor_read_tldr_async_v1(both_done).is_ready()).to_equal(true)
expect(reactor_read_tldr_fiber_step_v1(both_done).kind).to_equal(FIBER_STEP_YIELD)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bc0911efc79793d93b757a283eb02ac6602e2a60fecf1ff04658095046293e31`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bc0911efc79793d93b757a283eb02ac6602e2a60fecf1ff04658095046293e31`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bc0911efc79793d93b757a283eb02ac6602e2a60fecf1ff04658095046293e31`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/source_reader_reactor_async_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/source_reader_reactor_async_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/source_reader_reactor_async_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/source_reader_reactor_async_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/source_reader_reactor_async_spec.spl:167:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the read is pending until its IO completes, then carries the file text' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/source_reader_reactor_async_spec.spl:186:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'a read waiting for its data stays in the reading stage until the data arrives' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/source_reader_reactor_async_spec.spl:208:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'fails with the open error instead of hanging' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/source_reader_reactor_async_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/source_reader_reactor_async_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, traceability, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
