# Async SourceReader and the file fiber that waits on it

> Purpose: A SourceReader offers async counterparts of its reads

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async SourceReader and the file fiber that waits on it

Purpose: A SourceReader offers async counterparts of its reads

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/source_reader_async_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: A SourceReader offers async counterparts of its reads
(`read_src_async`, `update_tldr_async`). This manual states what a caller gets
from them, and how the per-file fiber run behaves when the reader's Future
resolves late: the fiber parks at its PARSE stage and finishes with the same
result as the synchronous run.
Audience: compiler-driver and build-runner engineers.

## What the reader can rely on
- A reader with no async backing resolves its async reads at once with the
  synchronous result.
- A fiber whose TLDR update is still pending parks once and resumes when the
  Future resolves; the run's TLDR text and errors match the synchronous run.
- A pending async parse counts as work in flight, so the scheduler never admits
  more fibers than the byte budget allows while it waits.

## Compatibility and limitations
Design step: section 19, rows S1-1 and S1-3, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md section 4 step 1.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md.
The late reader is a test double whose `update_tldr_async` stays pending until
the scenario completes it; no production reader resolves late yet.

## Scenarios

### Async SourceReader

#### when the reader has no async backing

#### the async reads await to the synchronous results

- Ask the file reader for a TLDR update and an AST of a missing source, async and sync
   - Expected: await_now(reader.update_tldr_async(missing)) equals `reader.update_tldr(missing)`
- Observe that the missing source has no AST on either path
   - Expected: src.is_none() is true
   - Expected: reader.read_src(missing).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask the file reader for a TLDR update and an AST of a missing source, async and sync")
val reader = file_source_reader_v1(".no_tldr_root")
val missing = "does/not/exist.spl"
expect(await_now(reader.update_tldr_async(missing))).to_equal(reader.update_tldr(missing))
step("Observe that the missing source has no AST on either path")
val src = await_now(reader.read_src_async(missing))
expect(src.is_none()).to_equal(true)
expect(reader.read_src(missing).is_none()).to_equal(true)
```

</details>

### File fiber run on an async reader

#### when the reader resolves one round late

#### each fiber parks once and the run finishes with the synchronous TLDR

- Run the pair synchronously as the reference
- Run the pair on the late reader, completing each Future one round after it was registered
- Observe one park per fiber, no errors, and the reference TLDR text
   - Expected: run.async_parks equals `PAIR_MODULE_COUNT`
   - Expected: run.error[0] equals ``
   - Expected: run.error[1] equals ``
   - Expected: run.done_order.len() equals `PAIR_MODULE_COUNT`
   - Expected: run.tldr[0] equals `sync_run.tldr[0]`
   - Expected: run.tldr[1] equals `sync_run.tldr[1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the pair synchronously as the reference")
val sync_run = file_fiber_run_v1(_pair_entries(), SlowReader(tag: "slow"), _imports, _path_of_key, ONE_WORKER, PAIR_BUDGET_BYTES)
step("Run the pair on the late reader, completing each Future one round after it was registered")
var run = file_fiber_begin_v1(_pair_entries(), ONE_WORKER, PAIR_BUDGET_BYTES)
val reader = SlowReader(tag: "slow")
var rounds = 0
while not file_fiber_finished_v1(run) and rounds < PAIR_ROUND_LIMIT:
    rounds = rounds + 1
    run.advance(_imports)
    for i in run.take_parse_requests():
        run.park_async(i, reader.update_tldr_async(run.entries[i].path))
    # round N resolves the futures registered in round N-1 (2nd poll)
    for d in run.poll_async():
        run.parse_done(d.index, reader.read_tldr(run.entries[d.index].path), d.err)
    # the run holds the pending futures; resolve them now (2nd poll)
    for k in 0..run.async_fut.len():
        val _done = run.async_fut[k].complete("")
file_fiber_end_v1(run)
step("Observe one park per fiber, no errors, and the reference TLDR text")
expect(run.async_parks).to_equal(PAIR_MODULE_COUNT)
expect(run.error[0]).to_equal("")
expect(run.error[1]).to_equal("")
expect(run.done_order.len()).to_equal(PAIR_MODULE_COUNT)
expect(run.tldr[0]).to_equal(sync_run.tldr[0])
expect(run.tldr[1]).to_equal(sync_run.tldr[1])
# a delayed parse legitimately shifts which fiber finishes first, so
# the delayed run is compared as a set; the resolved-at-once run
# below must match the synchronous order exactly
expect(run.done_order.contains(0)).to_be(true)
expect(run.done_order.contains(1)).to_be(true)
```

</details>

#### when the reader resolves at once

#### no fiber parks and the run matches the synchronous order and TLDR

- Run the pair synchronously, then on a reader whose async reads are resolved
- Observe no parks and identical completion order and TLDR text
   - Expected: ready_run.async_parks equals `0)  # oracle: a resolved Future never parks`
   - Expected: ready_run.done_order.len() equals `PAIR_MODULE_COUNT`
   - Expected: ready_run.done_order[0] equals `sync_run.done_order[0]`
   - Expected: ready_run.done_order[1] equals `sync_run.done_order[1]`
   - Expected: ready_run.tldr[0] equals `sync_run.tldr[0]`
   - Expected: ready_run.tldr[1] equals `sync_run.tldr[1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the pair synchronously, then on a reader whose async reads are resolved")
val sync_run = file_fiber_run_v1(_pair_entries(), SlowReader(tag: "slow"), _imports, _path_of_key, ONE_WORKER, PAIR_BUDGET_BYTES)
val ready_run = file_fiber_run_async_v1(_pair_entries(), ReadyReader(tag: "ready"), _imports, _path_of_key, ONE_WORKER, PAIR_BUDGET_BYTES)
step("Observe no parks and identical completion order and TLDR text")
expect(ready_run.async_parks).to_equal(0)  # oracle: a resolved Future never parks
expect(ready_run.done_order.len()).to_equal(PAIR_MODULE_COUNT)
expect(ready_run.done_order[0]).to_equal(sync_run.done_order[0])
expect(ready_run.done_order[1]).to_equal(sync_run.done_order[1])
expect(ready_run.tldr[0]).to_equal(sync_run.tldr[0])
expect(ready_run.tldr[1]).to_equal(sync_run.tldr[1])
```

</details>

#### when async parses stay pending under a tight byte budget

#### rejects over-admission: reserved bytes never exceed the budget

- Submit four modules whose estimates each fill the whole budget
- Drive the run, leaving the Futures pending for several rounds before resolving them
- Observe that every module finished and the reservation stayed within the budget
   - Expected: run.done_order.len() equals `TIGHT_MODULE_COUNT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Submit four modules whose estimates each fill the whole budget")
var entries: [FileFiberEntryV1] = []
for i in 0..TIGHT_MODULE_COUNT:
    entries = entries.push(FileFiberEntryV1(module_key: "b{i}", path: "virtual/b{i}.spl", est_bytes: TIGHT_EST_BYTES, content: "fn b{i}(): 0\n"))
var run = file_fiber_begin_v1(entries, ONE_WORKER, TIGHT_BUDGET_BYTES)
val reader = SlowReader(tag: "slow")
var rounds = 0
var max_reserved = 0
step("Drive the run, leaving the Futures pending for several rounds before resolving them")
while not file_fiber_finished_v1(run) and rounds < TIGHT_ROUND_LIMIT:
    rounds = rounds + 1
    run.advance(_imports)
    if run.sched.reserved > max_reserved: max_reserved = run.sched.reserved
    for i in run.take_parse_requests():
        run.park_async(i, reader.update_tldr_async(run.entries[i].path))
    for d in run.poll_async():
        run.parse_done(d.index, reader.read_tldr(run.entries[d.index].path), d.err)
    if rounds % TIGHT_RESOLVE_EVERY == 0:
        for k in 0..run.async_fut.len():
            val _done = run.async_fut[k].complete("")
file_fiber_end_v1(run)
step("Observe that every module finished and the reservation stayed within the budget")
expect(run.done_order.len()).to_equal(TIGHT_MODULE_COUNT)
expect(max_reserved <= TIGHT_BUDGET_BYTES).to_be(true)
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

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7889883ae30d2e7fe4dc55bfe0c2e0a8ff012107a5ef5fd068d36140462513c9`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7889883ae30d2e7fe4dc55bfe0c2e0a8ff012107a5ef5fd068d36140462513c9`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7889883ae30d2e7fe4dc55bfe0c2e0a8ff012107a5ef5fd068d36140462513c9`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/source_reader_async_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/source_reader_async_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/source_reader_async_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/source_reader_async_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/source_reader_async_spec.spl:98:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the async reads await to the synchronous results' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/source_reader_async_spec.spl:111:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'each fiber parks once and the run finishes with the synchronous TLDR' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/source_reader_async_spec.spl:144:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'no fiber parks and the run matches the synchronous order and TLDR' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/source_reader_async_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/source_reader_async_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, traceability, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
