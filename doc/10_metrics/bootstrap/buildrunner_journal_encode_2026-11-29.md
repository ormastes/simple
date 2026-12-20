# BuildRunner journal encoding baseline, 2026-11-29

This native microbenchmark exercises `task_runner_encode_v1` and `file_atomic_write` for PERF-10 in the [performance recovery plan](../../05_design/compiler/perf/compiler_bootstrap_build_runner_performance_recovery.md). One task is marked running and each task has a single unique output. Setup and dispatch are outside the timed regions. Five samples per size write the snapshot to the same scratch path.

| Input | Value |
|---|---|
| Measured revision | `ce0440fbf66afd72eaeb8cb55d97a8966abb727c` |
| Producer | Admitted AArch64 Stage 2, source pin `38cb1016a31f` |
| Producer SHA-256 | `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0` |
| Backend and runtime | LLVM, hosted C, shared Linux AArch64 host |
| Fixture SHA-256 | `c861f7744f9d0c650cffae74299e02263df5e52a5a5023609b441541f6ef32c6` |
| Output CSV SHA-256 | `52cda1ae3cad4bb123887a08cb79283736a5db77b19b2a6e5edd0d2dc605ac3f` |

| Tasks | Snapshot bytes | Median encode (ms) | Median atomic write (ms) |
|---:|---:|---:|---:|
| 32 | 2,735 | 5.086 | 4.428 |
| 64 | 5,391 | 12.134 | 4.710 |
| 128 | 10,731 | 26.308 | 5.567 |

Snapshot size roughly doubles when the task count doubles. Median encode time grew by 5.17× across a 4× increase in tasks. Each encode serializes the run and validates the whole task graph, including pairwise output overlap checks. These measurements cover a single snapshot encode and its atomic write call. A representative dispatch campaign can use the [BuildRunner journal stage trace](../../07_guide/tooling/buildrunner_stage_trace.md) to measure contribution to the critical path.

## Reproduce

Use the admitted producer, runtime capsule, and LLVM invocation in the [manifest lookup baseline](native_file_worker_reuse_lookup_2026-11-29.md#reproduce). Check out the measured revision above and substitute `journal_bench.spl` for `reuse_bench.spl` and `journal_bench` for `reuse_bench`. Run the resulting binary in the scratch directory with stdout redirected to `journal_bench.csv`.

```simple
use std.common.build_manager.contracts.{BuildTaskV1, BuildHostV1, BuildRunV1}
use std.common.task_runner.scheduler.{task_runner_start, task_runner_dispatch, task_runner_encode_v1}
use std.nogc_sync_mut.io.time_ops.{time_sample_monotonic_nanos_or_failure}
use std.nogc_sync_mut.io.file_ops.{file_atomic_write}

fn benchmark_run(count: i64) -> BuildRunV1:
    val digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    var tasks: [BuildTaskV1] = []
    for index in 0..count:
        tasks.push(BuildTaskV1(id: "unit{index}", attempt: 1, phase: "unit",
            producer_digest: digest, source_digest: digest, toolchain_digest: digest,
            dependencies: [], program: "compiler", args: [], inputs: [], outputs: ["out/unit{index}.o"],
            cache_key: digest, timeout_ms: 1000, memory_limit_bytes: 1, links: []))
    BuildRunV1(tasks: tasks, hosts: [BuildHostV1(id: "local", transport: "local", endpoint: "",
        workspace: ".", worker_program: "worker", worker_digest: digest, slots: 1)],
        keep_going: true, max_attempts: 1)

fn main() -> i64:
    print("tasks,sample,encoded_bytes,encode_ns,atomic_write_ns")
    for count in [32, 64, 128]:
        val task_state = task_runner_dispatch(task_runner_start(benchmark_run(count)), 0, "local")
        if task_state.error != "":
            print(task_state.error)
            return 1
        for sample in 0..5:
            val begin = time_sample_monotonic_nanos_or_failure()
            val payload = task_runner_encode_v1(task_state)
            val encoded = time_sample_monotonic_nanos_or_failure()
            if payload == "" or not file_atomic_write("journal.sdn", payload):
                return 2
            val written = time_sample_monotonic_nanos_or_failure()
            if begin < 0 or encoded < begin or written < encoded:
                return 3
            print("{count},{sample},{payload.byte_len()},{encoded - begin},{written - encoded}")
    0
```
