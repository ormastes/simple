# Detail Design: Carbon Fully Async BuildRunner + Compiler + Linker Pipeline

**Date:** 2026-12-08
**Status:** Implemented (`src/app/buildrunner/async_build_compiler_linker_v1.spl`)
**Architecture:** [carbon_fully_async_build_compiler_linker.md](../04_architecture/carbon_fully_async_build_compiler_linker.md)

---

## 1. Unit & Linker Async State Machine

Each compile unit progresses through a strict single-fiber state machine from source read to object emission, then streams directly into linker admission:

```text
queued -> reading -> parsing -> hir_mir -> codegen -> link_ready -> linked
   \         \          \          \          \           \
    +---------+----------+----------+----------+-----------+--> cancelled | failed
```

| State Constant | Value | Owner | Description |
|---|---|---|---|
| `ASYNC_UNIT_STATE_QUEUED` | `"queued"` | Parent orchestrator | Unit registered; awaiting byte-token + `max_inflight` admission |
| `ASYNC_UNIT_STATE_READING` | `"reading"` | Single file fiber | Async source read (`PIPELINE_STAGE_READ`) |
| `ASYNC_UNIT_STATE_PARSING` | `"parsing"` | Single file fiber | Lex/parse/interface extraction (`PIPELINE_STAGE_PARSE_IFACE`) |
| `ASYNC_UNIT_STATE_HIR_MIR` | `"hir_mir"` | Single file fiber | HIR/MIR lowering respecting SCC/macro/AOP barriers (`PIPELINE_STAGE_SEMANTIC_SCC`) |
| `ASYNC_UNIT_STATE_CODEGEN` | `"codegen"` | Single file fiber | Machine codegen & object emission (`PIPELINE_STAGE_LOWER_CODEGEN`) |
| `ASYNC_UNIT_STATE_LINK_READY` | `"link_ready"` | Fiber -> Parent handoff | Object emitted (`PIPELINE_STAGE_ASYNC_WRITE` complete); ready for immediate streaming link |
| `ASYNC_UNIT_STATE_LINKED` | `"linked"` | Parent / Resident Linker | Linked into target PE/COFF or ELF artifact and committed to deterministic ledger |
| `ASYNC_UNIT_STATE_CANCELLED` | `"cancelled"` | Parent cleanup | Mid-flight cancellation; all held byte tokens, memory bytes, and handles released |
| `ASYNC_UNIT_STATE_FAILED` | `"failed"` | Parent cleanup | Stage or link failure; deterministic rollback and cleanup complete |

---

## 2. `fibers_per_process` & Single-Fiber Invariant

### 2.1 Configuration Resolution (`async_resolve_fibers_per_process_v1`)

`AsyncBuildConfigV1` accepts:
- `fiber_mode`: `"default" | "explicit" | "auto"`
- `requested_fibers_per_process`: `i64` (used when `fiber_mode == "explicit"`)
- `host_workers`: `i64`
- `mem_budget`: `i64`
- `max_byte_tokens`: `i64`
- `max_inflight`: `i64`
- `target_format`: `"elf" | "coff"` (auto-detected or explicit)
- `allow_external_worker_split`: `bool = false` (**must** stay `false` by default)

Resolution rules:
1. `fiber_mode == "default"` (or empty): `resolved_fibers_per_process = 2` (`ASYNC_DEFAULT_FIBERS_PER_PROCESS = 2`).
2. `fiber_mode == "explicit"`: requires `requested_fibers_per_process >= 1`; `resolved_fibers_per_process = requested_fibers_per_process`.
3. `fiber_mode == "auto"`: computes `min(max(1, host_workers), max(1, max_inflight), max(1, max_byte_tokens / 1024))` clamped to at least `1`.
4. Any invalid `fiber_mode` or `explicit` count `< 1` fails validation deterministically before pipeline admission.

### 2.2 Zero-Subprocess Single-File Execution (`unit_subprocess_spawns == 0`)

- Every unit executes `reading -> parsing -> hir_mir -> codegen -> link_ready` inside one fiber in the resident process (`unit_subprocess_spawns == 0`).
- `AsyncCommitReceiptV1` records `unit_subprocess_spawns`, `fiber_mode`, `resolved_fibers_per_process`, and `single_fiber_per_unit: true`.

---

## 3. Concrete Data Structures (`async_build_compiler_linker_v1.spl`)

- `AsyncBuildConfigV1`: pipeline bounds (`workers`, `io_concurrency`, `mem_budget`, `max_byte_tokens`, `max_inflight`), `fiber_mode`, `requested_fibers_per_process`, `target_format`, `linker_mode` (`"internal:elf"` / `"internal:coff"`), `allow_external_worker_split`.
- `AsyncBuildUnitSpecV1`: `unit_id`, `source_path`, `source_digest`, `scc_id`, `est_bytes`, `io_tokens`, `has_macro_barrier`, `has_aop_barrier`, `dependencies`.
- `AsyncUnitRuntimeV1`: per-unit state (`queued`..`linked`/`cancelled`/`failed`), `unit_subprocess_spawns`, `held_tokens`, `held_mem`, `object_handle`, `object_digest`, `object_bytes`, `completion_seq`, `error`.
- `AsyncCommitEntryV1`: deterministic parent-authoritative ledger entry (`unit_id`, `source_digest`, `object_digest`, `object_bytes`, `commit_order`, `unit_subprocess_spawns`).
- `AsyncBuildOutcomeV1`: `ok`, `cancelled`, `exit_code`, `fiber_mode`, `resolved_fibers_per_process`, `unit_subprocess_spawns`, `peak_byte_tokens`, `peak_inflight`, `backpressure_stalls`, `link_ready_count`, `linked_count`, `cleaned_tokens`, `cleaned_mem_bytes`, `cleaned_handles_count`, `commits` (sorted by `unit_id`), `pipeline` (`ByteTokenPipelineV1`), `receipt_sdn`, `error`.

---

## 4. Streaming Compile -> Link Readiness & Backpressure

1. **Admission:** `async_pipeline_step_v1` polls `pipeline_poll_ready_v1` while `active_inflight < cfg.max_inflight` and `used_total_tokens <= cfg.max_byte_tokens`. If `max_inflight` or `max_byte_tokens` is saturated, upstream `queued -> reading` admissions stall (`backpressure_stalls` increments) while downstream `codegen -> link_ready -> linked` drains.
2. **Streaming Link Readiness:** Whenever a unit completes `PIPELINE_STAGE_LOWER_CODEGEN`, it enters `link_ready` (`object_handle`, `object_digest`, `object_bytes` populated). In the immediately following drain turn (`PIPELINE_STAGE_ASYNC_WRITE`), the resident linker (`internal:coff` or `internal:elf`) admits that unit if its dependencies are already `link_ready` or `linked`, transitioning it directly to `linked` without waiting for unrelated units that are still `queued`/`reading`/`parsing`.
3. **Deterministic Parent-Authoritative Commit:** Completion events may arrive in any order (`completion_seq` reflects actual completion order), but `commits` and the SDN receipt emit entries strictly sorted lexicographically by `unit_id`, guaranteeing byte-identical commit ledgers across schedule interleavings.
4. **Cancellation Cleanup:** Calling `async_pipeline_cancel_v1` (or hitting `cancel_after_steps` / an unrecoverable error) invokes `pipeline_cancel_cleanup_v1`, transitions non-terminal units to `cancelled`, zeroes `used_total_tokens`, `sched.reserved`, `stage_inflight`, and records exact cleaned resource counts (`cleaned_tokens`, `cleaned_mem_bytes`, `cleaned_handles_count`).

---

## 5. SDN Receipt Schema (Default Format)

`schema: simple-carbon-async-pipeline-receipt/v1`

```sdn
schema: "simple-carbon-async-pipeline-receipt/v1"
status: "ok"
fiber_mode: "default"
resolved_fibers_per_process: 2
unit_subprocess_spawns: 0
linker_mode: "internal:coff"
units_total: 3
link_ready_count: 3
linked_count: 3
peak_byte_tokens: 4096
peak_inflight: 2
backpressure_stalls: 1
cleaned_tokens: 4096
cleaned_mem_bytes: 4096
cancelled: false

commits |unit_id, source_digest, object_digest, object_bytes, commit_order, unit_subprocess_spawns|
    ...
```