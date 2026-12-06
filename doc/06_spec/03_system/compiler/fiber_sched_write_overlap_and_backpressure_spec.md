# Carbon FiberSchedV1 IO_WRITE Lane, Byte-Bounded Backpressure & Overlap Telemetry

> Verifies the 7-lane Carbon `FiberSchedV1` scheduler (`FIBER_WORK_IO_WRITE = 6`, `FIBER_WORK_CLASS_COUNT = 7`), byte-bounded in-flight queue backpressure, the no-deadlock progress rule under backpressure, `FileFiberRunV1` writeback stage mapping, and deterministic `simple-carbon-fiber-sched-v1` SDN telemetry: 1. Slow-read (`IO_FILE`), CPU (`CPU_PARSE`/`CPU_LOWER`), and slow-write (`IO_WRITE`) fibers overlap in the same active tick across `jobs=1, 2, 4` worker topologies. 2. When `queued_bytes >= max_queued_bytes`, `IO_FILE` and `NET` admission pauses (`backpressure_pauses > 0`) while `IO_WRITE` and `CPU_LOWER` keep admitting and draining; once `fiber_sched_queue_bytes_release` lowers `queued_bytes < max_queued_bytes`, paused `IO_FILE`/`NET` fibers resume cleanly with zero deadlock. 3. When only backpressured `IO_FILE` fibers remain and `runnable == 0` with `external_inflight == 0`, the no-deadlock progress rule admits one fiber at a time so the run always terminates cleanly. 4. `simple-carbon-fiber-sched-v1` SDN telemetry reports `io_write`, `queued_bytes`, `max_queued_bytes`, `peak_queued_bytes`, and `backpressure_pauses`, and `FileFiberRunV1` routes `FILE_FIBER_WRITE` object/SMF writeback onto `FIBER_WORK_IO_WRITE`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Carbon FiberSchedV1 IO_WRITE Lane, Byte-Bounded Backpressure & Overlap Telemetry

Verifies the 7-lane Carbon `FiberSchedV1` scheduler (`FIBER_WORK_IO_WRITE = 6`, `FIBER_WORK_CLASS_COUNT = 7`), byte-bounded in-flight queue backpressure, the no-deadlock progress rule under backpressure, `FileFiberRunV1` writeback stage mapping, and deterministic `simple-carbon-fiber-sched-v1` SDN telemetry: 1. Slow-read (`IO_FILE`), CPU (`CPU_PARSE`/`CPU_LOWER`), and slow-write (`IO_WRITE`) fibers overlap in the same active tick across `jobs=1, 2, 4` worker topologies. 2. When `queued_bytes >= max_queued_bytes`, `IO_FILE` and `NET` admission pauses (`backpressure_pauses > 0`) while `IO_WRITE` and `CPU_LOWER` keep admitting and draining; once `fiber_sched_queue_bytes_release` lowers `queued_bytes < max_queued_bytes`, paused `IO_FILE`/`NET` fibers resume cleanly with zero deadlock. 3. When only backpressured `IO_FILE` fibers remain and `runnable == 0` with `external_inflight == 0`, the no-deadlock progress rule admits one fiber at a time so the run always terminates cleanly. 4. `simple-carbon-fiber-sched-v1` SDN telemetry reports `io_write`, `queued_bytes`, `max_queued_bytes`, `peak_queued_bytes`, and `backpressure_pauses`, and `FileFiberRunV1` routes `FILE_FIBER_WRITE` object/SMF writeback onto `FIBER_WORK_IO_WRITE`.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #CARBON-M4 |
| Category | Compiler |
| Status | Active |
| Requirements | doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md |
| Plan | doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md |
| Research | N/A |
| Source | `test/03_system/compiler/fiber_sched_write_overlap_and_backpressure_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the 7-lane Carbon `FiberSchedV1` scheduler (`FIBER_WORK_IO_WRITE = 6`,
`FIBER_WORK_CLASS_COUNT = 7`), byte-bounded in-flight queue backpressure, the
no-deadlock progress rule under backpressure, `FileFiberRunV1` writeback stage
mapping, and deterministic `simple-carbon-fiber-sched-v1` SDN telemetry:
1. Slow-read (`IO_FILE`), CPU (`CPU_PARSE`/`CPU_LOWER`), and slow-write
   (`IO_WRITE`) fibers overlap in the same active tick across `jobs=1, 2, 4`
   worker topologies.
2. When `queued_bytes >= max_queued_bytes`, `IO_FILE` and `NET` admission
   pauses (`backpressure_pauses > 0`) while `IO_WRITE` and `CPU_LOWER` keep
   admitting and draining; once `fiber_sched_queue_bytes_release` lowers
   `queued_bytes < max_queued_bytes`, paused `IO_FILE`/`NET` fibers resume
   cleanly with zero deadlock.
3. When only backpressured `IO_FILE` fibers remain and `runnable == 0` with
   `external_inflight == 0`, the no-deadlock progress rule admits one fiber at
   a time so the run always terminates cleanly.
4. `simple-carbon-fiber-sched-v1` SDN telemetry reports `io_write`,
   `queued_bytes`, `max_queued_bytes`, `peak_queued_bytes`, and
   `backpressure_pauses`, and `FileFiberRunV1` routes `FILE_FIBER_WRITE`
   object/SMF writeback onto `FIBER_WORK_IO_WRITE`.

## Syntax
```simple
use std.common.task_runner.fiber_scheduler.{
    FIBER_WORK_IO_FILE, FIBER_WORK_CPU_PARSE, FIBER_WORK_CPU_LOWER,
    FIBER_WORK_NET, FIBER_WORK_IO_WRITE, FIBER_WORK_CLASS_COUNT,
    fiber_lane_caps_carbon_default, fiber_sched_new, fiber_sched_with_lanes,
    fiber_sched_set_max_queued_bytes, fiber_sched_queue_bytes_add,
    fiber_sched_queue_bytes_release, fiber_sched_is_backpressured,
    fiber_sched_carbon_receipt_sdn
}
```

## Operator workflow
```bash
SIMPLE_LIB=src SIMPLE_BINARY=bin/local/simple bin/local/simple test test/03_system/compiler/fiber_sched_write_overlap_and_backpressure_spec.spl --mode=interpreter
```

## Compatibility and limitations
Deterministic single-carrier execution exercising pure immutable `FiberSchedV1`
transitions and `FileFiberRunV1` host callbacks without spawning external
subprocesses or reading raw environment variables.

## Scenarios

### Carbon FiberSchedV1 IO_WRITE lane, byte backpressure, and telemetry

#### slow-read, CPU, and slow-write stage overlap across worker topologies

#### overlaps IO_FILE, CPU_PARSE, CPU_LOWER, and IO_WRITE in the same active tick for jobs=1, 2, 4

- Verify FIBER_WORK_IO_WRITE is the 7th dense work class and default Carbon caps enable io_write
   - Expected: FIBER_WORK_IO_WRITE equals `6`
   - Expected: FIBER_WORK_CLASS_COUNT equals `7`
   - Expected: caps4.io_write equals `caps4.io_file`
- Execute overlapping slow-read, CPU parse/lower, and slow-write tick on jobs=1, jobs=2, and jobs=4
   - Expected: finished.reserved equals `0`
   - Expected: fiber_sched_lane_peak(finished, FIBER_WORK_IO_FILE) equals `1`
   - Expected: fiber_sched_lane_peak(finished, FIBER_WORK_CPU_PARSE) equals `1`
   - Expected: fiber_sched_lane_peak(finished, FIBER_WORK_CPU_LOWER) equals `1`
   - Expected: fiber_sched_lane_peak(finished, FIBER_WORK_IO_WRITE) equals `1`
   - Expected: fiber_sched_lane_completed(finished, FIBER_WORK_IO_FILE) equals `1`
   - Expected: fiber_sched_lane_completed(finished, FIBER_WORK_IO_WRITE) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M4-001
step("Verify FIBER_WORK_IO_WRITE is the 7th dense work class and default Carbon caps enable io_write")
expect(FIBER_WORK_IO_WRITE).to_equal(6)
expect(FIBER_WORK_CLASS_COUNT).to_equal(7)
val caps4 = fiber_lane_caps_carbon_default(4)
expect(caps4.io_write).to_equal(caps4.io_file)
expect(caps4.io_write).to_be_greater_than(0)

step("Execute overlapping slow-read, CPU parse/lower, and slow-write tick on jobs=1, jobs=2, and jobs=4")
for jobs in [1, 2, 4]:
    val finished = _run_overlap_tick_for_topology(jobs)
    expect(fiber_sched_all_done(finished)).to_be(true)
    expect(finished.reserved).to_equal(0)
    expect(fiber_sched_lane_peak(finished, FIBER_WORK_IO_FILE)).to_equal(1)
    expect(fiber_sched_lane_peak(finished, FIBER_WORK_CPU_PARSE)).to_equal(1)
    expect(fiber_sched_lane_peak(finished, FIBER_WORK_CPU_LOWER)).to_equal(1)
    expect(fiber_sched_lane_peak(finished, FIBER_WORK_IO_WRITE)).to_equal(1)
    expect(fiber_sched_lane_completed(finished, FIBER_WORK_IO_FILE)).to_equal(1)
    expect(fiber_sched_lane_completed(finished, FIBER_WORK_IO_WRITE)).to_equal(1)
```

</details>

#### byte-bounded queue backpressure and drain prioritization

#### pauses IO_FILE and NET while draining IO_WRITE and CPU_LOWER, then resumes cleanly after byte release

- Configure max_queued_bytes=1024 and fill buffered bytes to the ceiling
   - Expected: s.queued_bytes equals `1024`
   - Expected: s.peak_queued_bytes equals `1024`
- Submit pending IO_FILE, NET, CPU_LOWER, and IO_WRITE fibers and run admission under backpressure
   - Expected: s.fiber_state[0] equals `FIBER_STATE_PENDING`
   - Expected: s.fiber_state[1] equals `FIBER_STATE_PENDING`
   - Expected: s.fiber_state[2] equals `FIBER_STATE_READY`
   - Expected: s.fiber_state[3] equals `FIBER_STATE_READY`
   - Expected: s.pending equals `[0, 1]`
- Drain active IO_WRITE and CPU_LOWER consumers and release queued bytes below the ceiling
   - Expected: s.queued_bytes equals `512`
   - Expected: s.peak_queued_bytes equals `1024`
   - Expected: fiber_sched_lane_completed(s, FIBER_WORK_IO_WRITE) equals `1`
   - Expected: fiber_sched_lane_completed(s, FIBER_WORK_CPU_LOWER) equals `1`
- Confirm previously paused IO_FILE and NET fibers resume and complete, and byte release clamps at zero
   - Expected: s.fiber_state[0] equals `FIBER_STATE_READY`
   - Expected: s.fiber_state[1] equals `FIBER_STATE_READY`
   - Expected: s.queued_bytes equals `0`
   - Expected: s.peak_queued_bytes equals `1024`
   - Expected: s.reserved equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 58 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M4-001
step("Configure max_queued_bytes=1024 and fill buffered bytes to the ceiling")
val caps = fiber_lane_caps_carbon_default(2)
var s = fiber_sched_with_lanes(fiber_sched_new([0, 0], 10000), caps)
s = fiber_sched_set_max_queued_bytes(s, 1024)
expect(fiber_sched_is_backpressured(s)).to_be(false)
s = fiber_sched_queue_bytes_add(s, 1024)
expect(fiber_sched_is_backpressured(s)).to_be(true)
expect(s.queued_bytes).to_equal(1024)
expect(s.peak_queued_bytes).to_equal(1024)

step("Submit pending IO_FILE, NET, CPU_LOWER, and IO_WRITE fibers and run admission under backpressure")
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_FILE)   # id 0
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_NET)       # id 1
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_CPU_LOWER) # id 2
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_WRITE)  # id 3
s = fiber_sched_admit(s)

expect(s.fiber_state[0]).to_equal(FIBER_STATE_PENDING)
expect(s.fiber_state[1]).to_equal(FIBER_STATE_PENDING)
expect(s.fiber_state[2]).to_equal(FIBER_STATE_READY)
expect(s.fiber_state[3]).to_equal(FIBER_STATE_READY)
expect(s.backpressure_pauses).to_be_greater_than(0)
expect(s.pending).to_equal([0, 1])

step("Drain active IO_WRITE and CPU_LOWER consumers and release queued bytes below the ceiling")
# Pick both active consumers (fiber 2 and fiber 3) while IO_FILE/NET remain paused.
val pick_a = fiber_sched_pick(s, 0)
s = pick_a.sched
val pick_b = fiber_sched_pick(s, 1)
s = pick_b.sched
expect(pick_a.fiber == 2 or pick_a.fiber == 3).to_be(true)
expect(pick_b.fiber == 2 or pick_b.fiber == 3).to_be(true)
# Complete the first consumer while the second is still running; release 512 bytes as write drains.
s = fiber_sched_complete(s, 0, pick_a.fiber, fiber_step_done())
s = fiber_sched_queue_bytes_release(s, 512)
expect(s.queued_bytes).to_equal(512)
expect(s.peak_queued_bytes).to_equal(1024)
expect(fiber_sched_is_backpressured(s)).to_be(false)
# Completing the second consumer triggers normal admission of the paused IO_FILE and NET fibers.
s = fiber_sched_complete(s, 1, pick_b.fiber, fiber_step_done())
expect(fiber_sched_lane_completed(s, FIBER_WORK_IO_WRITE)).to_equal(1)
expect(fiber_sched_lane_completed(s, FIBER_WORK_CPU_LOWER)).to_equal(1)

step("Confirm previously paused IO_FILE and NET fibers resume and complete, and byte release clamps at zero")
expect(s.fiber_state[0]).to_equal(FIBER_STATE_READY)
expect(s.fiber_state[1]).to_equal(FIBER_STATE_READY)
for _round in 0..4:
    for w in 0..2:
        val pick = fiber_sched_pick(s, w)
        s = pick.sched
        if pick.fiber >= 0:
            s = fiber_sched_complete(s, w, pick.fiber, fiber_step_done())
s = fiber_sched_queue_bytes_release(s, 9999)
expect(s.queued_bytes).to_equal(0)
expect(s.peak_queued_bytes).to_equal(1024)
expect(fiber_sched_all_done(s)).to_be(true)
expect(s.reserved).to_equal(0)
```

</details>

#### prioritizes IO_WRITE over CPU_PARSE under tight budget while backpressured

- Create a tight-budget scheduler backpressured at 512 bytes with pending IO_FILE, CPU_PARSE, and IO_WRITE
- Verify IO_WRITE is admitted first to drain buffers while IO_FILE remains paused
   - Expected: s.fiber_state[2] equals `FIBER_STATE_READY`
   - Expected: s.fiber_state[1] equals `FIBER_STATE_PENDING`
   - Expected: s.fiber_state[0] equals `FIBER_STATE_PENDING`
   - Expected: s.backpressure_pauses equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M4-001
step("Create a tight-budget scheduler backpressured at 512 bytes with pending IO_FILE, CPU_PARSE, and IO_WRITE")
var s = fiber_sched_new([0], 64)
s = fiber_sched_set_max_queued_bytes(s, 512)
s = fiber_sched_queue_bytes_add(s, 512)
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_FILE)   # id 0
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_CPU_PARSE) # id 1
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_WRITE)  # id 2
s = fiber_sched_admit(s)

step("Verify IO_WRITE is admitted first to drain buffers while IO_FILE remains paused")
expect(s.fiber_state[2]).to_equal(FIBER_STATE_READY)
expect(s.fiber_state[1]).to_equal(FIBER_STATE_PENDING)
expect(s.fiber_state[0]).to_equal(FIBER_STATE_PENDING)
expect(s.backpressure_pauses).to_equal(1)
```

</details>

#### no-deadlock progress rule under backpressure

#### admits one pending IO_FILE fiber when runnable == 0 and external_inflight == 0

- Submit only IO_FILE fibers to a backpressured scheduler with zero runnable and zero external inflight
- Confirm backpressure pause is recorded and the progress rule admits exactly one fiber
   - Expected: s.fiber_state[0] equals `FIBER_STATE_READY`
   - Expected: s.fiber_state[1] equals `FIBER_STATE_PENDING`
   - Expected: fiber_sched_runnable_count(s) equals `1`
- Drain both IO_FILE fibers through progress admission without deadlock
   - Expected: s.reserved equals `0`
   - Expected: fiber_sched_lane_completed(s, FIBER_WORK_IO_FILE) equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M4-001
step("Submit only IO_FILE fibers to a backpressured scheduler with zero runnable and zero external inflight")
var s = fiber_sched_new([0], 1000)
s = fiber_sched_set_max_queued_bytes(s, 256)
s = fiber_sched_queue_bytes_add(s, 512)
s = fiber_sched_submit_in_lane(s, 32, FIBER_WORK_IO_FILE) # id 0
s = fiber_sched_submit_in_lane(s, 32, FIBER_WORK_IO_FILE) # id 1
s = fiber_sched_admit(s)

step("Confirm backpressure pause is recorded and the progress rule admits exactly one fiber")
expect(s.backpressure_pauses).to_be_greater_than(0)
expect(s.fiber_state[0]).to_equal(FIBER_STATE_READY)
expect(s.fiber_state[1]).to_equal(FIBER_STATE_PENDING)
expect(fiber_sched_runnable_count(s)).to_equal(1)

step("Drain both IO_FILE fibers through progress admission without deadlock")
var rounds = 0
while rounds < 8 and not fiber_sched_all_done(s):
    val pick = fiber_sched_pick(s, 0)
    s = pick.sched
    if pick.fiber >= 0:
        s = fiber_sched_complete(s, 0, pick.fiber, fiber_step_done())
    rounds = rounds + 1
expect(fiber_sched_all_done(s)).to_be(true)
expect(s.reserved).to_equal(0)
expect(fiber_sched_lane_completed(s, FIBER_WORK_IO_FILE)).to_equal(2)
```

</details>

#### simple-carbon-fiber-sched-v1 SDN telemetry and FileFiber writeback stage

#### reports io_write, queued_bytes, max_queued_bytes, peak_queued_bytes, and backpressure_pauses in SDN

- Verify FileFiber writeback stage maps directly to FIBER_WORK_IO_WRITE
   - Expected: file_fiber_stage_work_class_v1(FILE_FIBER_WRITE) equals `FIBER_WORK_IO_WRITE`
- Run a Carbon FileFiber pipeline with lowering and object writeback enabled under a 256-byte ceiling
   - Expected: writes equals `3`
   - Expected: run.done_order.len() equals `3`
   - Expected: run.sched.queued_bytes equals `0`
   - Expected: fiber_sched_lane_completed(run.sched, FIBER_WORK_IO_WRITE) equals `3`
- Render simple-carbon-fiber-sched-v1 SDN telemetry with backpressure and io_write fields


<details>
<summary>Executable SSpec</summary>

Runnable source: 55 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M4-001
step("Verify FileFiber writeback stage maps directly to FIBER_WORK_IO_WRITE")
expect(file_fiber_stage_work_class_v1(FILE_FIBER_WRITE)).to_equal(FIBER_WORK_IO_WRITE)

step("Run a Carbon FileFiber pipeline with lowering and object writeback enabled under a 256-byte ceiling")
val entries = [
    FileFiberEntryV1(module_key: "mod_a", path: "virtual/mod_a.spl", est_bytes: 128, content: "use mod_b\n"),
    FileFiberEntryV1(module_key: "mod_b", path: "virtual/mod_b.spl", est_bytes: 128, content: "fn b(): 1\n"),
    FileFiberEntryV1(module_key: "mod_c", path: "virtual/mod_c.spl", est_bytes: 128, content: "fn c(): 2\n")
]
val opts = CarbonFileFiberOptionsV1(
    enable_cache_check: false,
    enable_net_fetch: false,
    enable_lower: true,
    sort_lpt: true,
    lane_caps: fiber_lane_caps_carbon_default(2),
    enable_write: true,
    max_queued_bytes: 256)
var run = file_fiber_begin_carbon_v1(entries, [0, 0], 100000, opts)
var writes = 0
while not file_fiber_finished_v1(run):
    run.advance(_imports_from_source)
    for i in run.take_parse_requests():
        run.parse_done(i, "tldr:" + run.entries[i].module_key, "")
    for i in run.take_lower_requests():
        run.lower_done(i, "")
    for i in run.take_write_requests():
        writes = writes + 1
        run.write_done(i, "")
file_fiber_end_v1(run)

expect(writes).to_equal(3)
expect(run.done_order.len()).to_equal(3)
expect(run.sched.queued_bytes).to_equal(0)
expect(run.sched.peak_queued_bytes).to_be_greater_than(0)
expect(fiber_sched_lane_completed(run.sched, FIBER_WORK_IO_WRITE)).to_equal(3)

step("Render simple-carbon-fiber-sched-v1 SDN telemetry with backpressure and io_write fields")
var s = fiber_sched_with_lanes(fiber_sched_new([0, 0], 4096), fiber_lane_caps_carbon_default(2))
s = fiber_sched_set_max_queued_bytes(s, 512)
s = fiber_sched_queue_bytes_add(s, 768)
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_FILE)
s = fiber_sched_submit_in_lane(s, 64, FIBER_WORK_IO_WRITE)
s = fiber_sched_admit(s)
val pick_w = fiber_sched_pick(s, 0)
s = fiber_sched_queue_bytes_release(pick_w.sched, 512)
s = fiber_sched_complete(s, 0, pick_w.fiber, fiber_step_done())
val receipt = fiber_sched_carbon_receipt_sdn(s)

expect(receipt).to_contain("schema: simple-carbon-fiber-sched-v1")
expect(receipt).to_contain("queued_bytes: 256")
expect(receipt).to_contain("max_queued_bytes: 512")
expect(receipt).to_contain("peak_queued_bytes: 768")
expect(receipt).to_contain("backpressure_pauses: 1")
expect(receipt).to_contain("io_write, 32, 0, 1, 1")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md`
- **Plan:** `doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md`


</details>
