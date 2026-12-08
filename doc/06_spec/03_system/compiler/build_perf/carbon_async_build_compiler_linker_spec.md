# carbon_async_build_compiler_linker_spec

> System-level verification for the Carbon Fully Async BuildRunner + Compiler + Linker Pipeline (`src/app/buildrunner/async_build_compiler_linker_v1.spl`). Readers: build runner, compiler driver, and linker maintainers.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Source | `test/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.spl` |
| Updated | 2026-12-08 |

## Purpose and Audience

Verifies the seven core contracts of the Carbon Fully Async BuildRunner + Compiler + Linker Pipeline:

1. **Configurable `fibers_per_process` (`REQ-CA-001`):** Supports `default` (`2`), explicit `N >= 1` (rejecting `< 1`), and `auto`, recording `fiber_mode` and `resolved_fibers_per_process` in the SDN receipt.
2. **Bounded Byte-Token & Max-Inflight Backpressure (`REQ-CA-002`):** Enforces `peak_byte_tokens <= max_byte_tokens` and `peak_inflight <= max_inflight`, stalling upstream reads (`backpressure_stalls > 0`) while downstream drains without deadlock.
3. **Streaming Compile -> Link Readiness (`REQ-CA-003`):** Transitions completed units from `codegen` to `link_ready` and admits them into `linked` ahead of slower units still in upstream stages.
4. **Deterministic Parent-Authoritative Commit (`REQ-CA-004`):** Parent commits ledger entries strictly sorted by `unit_id` regardless of completion order.
5. **Cancellation Resource Cleanup (`REQ-CA-005`):** Mid-flight cancellation releases 100% of held byte tokens, memory bytes, and stage handles and marks non-terminal units `cancelled`.
6. **SDN Receipt by Default (`REQ-CA-006`):** Emits `schema: "simple-carbon-async-pipeline-receipt/v1"` covering both Windows (`internal:coff`) and Linux (`internal:elf`).
7. **Single-Process / Single-Fiber `source -> .o` Default (`REQ-CA-007`):** Enforces `unit_subprocess_spawns == 0` across all default modes (`read -> parse -> hir_mir -> codegen -> link_ready` in one process/fiber) and rejects accidental external worker splitting on the default path.

## Operator Workflow

```powershell
$env:SIMPLE_LIB = "C:\dev\wt-bp\carbon-async-pipeline\src"
simple test test/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.spl --mode=interpreter
```

## Scenarios

1. **`REQ-CA-001`:** `fibers_per_process` resolution across `default` (`2`), `explicit` (`6`, `0` rejected), and `auto` (`3`).
2. **`REQ-CA-002`:** 3 units (`1024` tokens each) bounded by `max_byte_tokens = 2048`, `max_inflight = 2` verify backpressure stalls and bounded peaks.
3. **`REQ-CA-003`:** Drain-first streaming ensures `u_first:link_ready` executes before `u_third:codegen`.
4. **`REQ-CA-004`:** Out-of-order submission (`z_mod`, `a_mod`, `m_mod`) commits deterministically as `a_mod`, `m_mod`, `z_mod`.
5. **`REQ-CA-005`:** Cancellation after 3 steps yields `exit_code == 130`, `used_total_tokens == 0`, `sched.reserved == 0`, and cleaned handles/tokens/bytes > 0.
6. **`REQ-CA-006`:** Validates SDN receipt headers, counters, and commit table plus Windows PE/COFF vs Linux ELF linker mode selection.
7. **`REQ-CA-007`:** Single-file `source -> .o` pipeline runs with `unit_subprocess_spawns == 0` across `default` and `auto` modes, and rejects `allow_external_worker_split: true` on the default lane.
