# runner_async_pipeline_spec

> System-level verification for Wave 4 (`BP-W4-RUNNER`): runner-independent compiler service fast path, append-only batched durable journal, and bounded byte-token async pipeline. Readers: compiler driver, build runner, and task scheduler maintainers.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Source | `test/03_system/compiler/build_perf/runner_async_pipeline_spec.spl` |
| Updated | 2026-12-07 |

## Purpose and Audience

Verifies three core build-performance invariants across `std.common.task_runner.*` and `app.buildrunner.*`:

1. **Shared Compiler Service API (Orthogonal to Runner):** `CompilerServiceRequestV1` / `CompilerServiceResponseV1` decouples runner enablement (`off`, `on-cold`, `on-warm`) and process pooling (`pool_size`) from `file_workers`, `compiler_threads`, and `io_concurrency`, short-circuits exact verified repeats before graph or journal initialization, and coalesces tiny independent units below measured byte/task dispatch thresholds.
2. **Append-Only Batched Durable Journal:** Replaces per-dispatch full `journal.sdn` rewrites with checksummed append-only WAL batches (`journal.events.wal` with `COMMIT_BATCH` markers) and bounded checkpoint compaction, preserving torn-tail crash recovery and idempotent retry semantics.
3. **Bounded Byte-Token Async Pipeline:** Extends `FiberSchedV1` and `ByteTokenPipelineV1` with bounded byte-token backpressure queues overlapping async read, parse/interface extraction, ready-SCC semantic work (respecting SCC, macro, and AOP barriers), HIR/MIR/codegen, and async object writeback, with adaptive stage concurrency, memory admission, and guaranteed cancellation resource cleanup.

## Operator Workflow

Run on Windows (with `SIMPLE_LIB` set to the worktree `src` directory):

```powershell
$env:SIMPLE_LIB = "C:\dev\wt-bp\w4-runner\src"
simple test test/03_system/compiler/build_perf/runner_async_pipeline_spec.spl --mode=interpreter
```

## Scenarios

1. **Runner `OFF` / `ON cold` / `ON warm` and Pool `ON` / `OFF` Output Parity (`REQ-BP-W4-001`):** Verifies orthogonal concurrency policy validation, identical `request_digest` across runner modes, and identical sorted `artifacts` and `diagnostics` across direct execution, BuildRunner without pool, BuildRunner with `CarbonProcessPoolV1`, and warm BuildRunner.
2. **Tiny-Task Coalescing & Exact-Repeat Short-Circuit (`REQ-BP-W4-002`, `REQ-BP-W4-003`):** Verifies independent tiny units coalesce while barriered/heavy units stay isolated; verifies `on-warm` short-circuits with `short_circuited=true`, `graph_initialized=false`, `journal_initialized=false`, and `worker_dispatches=0`, and re-executes when on-disk outputs are tampered.
3. **BuildRunner CLI Exact-Repeat Short-Circuit (`REQ-BP-W4-004`):** Verifies `builder_cli_run_locked_v1` seals `verified_run.sdn` on first run, passes `builder_cli_verify_v1`, and executes `0` worker spawns on an exact repeat.
4. **Sequential vs Async-Pipelined Parity & SCC/Macro/AOP Barriers (`REQ-BP-W4-005`):** Verifies `compiler_service_execute_pipelined_v1` produces identical artifacts/diagnostics to `compiler_service_execute_sequential_v1` while enforcing macro and AOP semantic barriers.
5. **Bounded Byte-Token Backpressure & Adaptive Stage Concurrency (`REQ-BP-W4-006`):** Verifies `peak_total_tokens <= max_total_byte_tokens`, backpressure stalling on upstream prefetch while downstream drains, and `fiber_sched_adapt_lane_caps` scaling upstream `io_file` / `cpu_parse` down under >=75% memory or token pressure.
6. **Guaranteed Cancellation Resource Cleanup (`REQ-BP-W4-007`):** Cancels a multi-unit pipeline mid-flight and verifies `used_total_tokens == 0`, `sched.reserved == 0`, `sched.queued_bytes == 0`, `stage_inflight == [0,0,0,0,0]`, and all stage handles cleaned.
7. **Append-Only Batched WAL Crash Recovery & Idempotent Retry (`REQ-BP-W4-008`, `REQ-BP-W4-009`):** Verifies `task_journal_replay_wal_v1` and `task_runner_decode_with_wal_v1` recover committed `DISPATCH`/`REAP`/`RETRY` batches while discarding an uncommitted torn tail, and verifies idempotent re-application of the same WAL events.
