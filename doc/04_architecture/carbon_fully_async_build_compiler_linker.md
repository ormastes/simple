# Architecture: Carbon Fully Async BuildRunner + Compiler + Linker Pipeline

**Date:** 2026-12-08
**Status:** Accepted Architecture (Plane 3)
**Baseline:** `origin/release/1.0.0` (`81ab75a8ce9b`)
**Related Contracts:**
- [simple_ring_async_base.md](simple_ring_async_base.md)
- [nogc_async_unified_backend.md](nogc_async_unified_backend.md)
- [parallel_ownership_model.md](language/parallel_ownership_model.md)
- [carbon_parallel_build_scheduler_v1.md](../05_design/compiler/incremental_build/carbon_parallel_build_scheduler_v1.md)

---

## 1. Architectural Invariants

1. **Single-Process / Single-Fiber `source -> .o` Default (`unit_subprocess_spawns == 0`):**
   - Every compile unit's end-to-end pipeline (`read -> parse -> HIR -> MIR -> codegen -> emit_obj`) executes inside **one OS process and one logical fiber** by default across Direct CLI, BuildRunner, TestRunner, and multi-file parallel builds.
   - Stage-splitting (`--parse-shard`, `--hir-shard`, `--mir-shard`) and per-unit child spawning (`SIMPLE_FILE_WORKER_UNIT=1`) are strictly forbidden in the default path; external worker splitting is **opt-in / explicit memory-guard fallback only**.
2. **Configurable `fibers_per_process`:**
   - Process-level fiber concurrency supports three explicit configurations:
     - `default` -> **`2`** compiler fibers per process (`fiber_mode = "default"`, `resolved_fibers_per_process = 2`),
     - explicit integer **`N >= 1`** (`fiber_mode = "explicit"`, `resolved_fibers_per_process = N`),
     - **`auto`** (`fiber_mode = "auto"`, resolved dynamically from host worker capacity and memory/byte-token ceilings).
3. **MDSOC Layering & Resident Single-Process Path:**
   ```text
   BuildRunner (app.buildrunner.async_build_compiler_linker_v1)
     -> CompilerServiceAdapter / CompilerService (std.common.task_runner.compiler_service)
     -> FiberScheduler / ByteTokenPipeline (std.common.task_runner.fiber_scheduler)
     -> Per-Fiber ParseContext + HIR/MIR + Codegen (in-memory .o / MappedWriter)
     -> Resident Linker (internal PE/COFF on Windows, internal ELF on Linux/FreeBSD)
   ```
   - `BuildRunner` owns session orchestration, byte-token admission, dependency/SCC readiness, and the deterministic parent-authoritative commit ledger.
   - `CompilerService` owns canonical request validation, digests, and coalescing policy (`simple_common`, zero OS/sync-IO).
   - `FiberScheduler` (`FiberSchedV1` + `ByteTokenPipelineV1`) owns bounded byte-token backpressure, drain-first stage admission, adaptive throttling, and cancellation resource cleanup.
   - `Linker` (`internal_link_native` ELF / `coff_link_*` PE/COFF) consumes `link_ready` object handles directly in the resident process without spawning external `lld`/`clang` unless explicitly requested.
4. **Parallel-Ownership & Deterministic Parent-Authoritative Commit:**
   - Fibers borrow immutable unit descriptors (`unit_id`, `source_path`, `source_digest`, `est_bytes`, `dependencies`) and produce child-local compile/emit results (`object_handle`, `object_digest`, `object_bytes`).
   - Only the parent orchestrator mutates the canonical commit ledger and linker admission queue, validating dependency satisfaction and committing receipts in deterministic `unit_id` lexicographic order regardless of out-of-order fiber completion.
5. **Bounded Byte-Token Backpressure:**
   - Global `max_total_byte_tokens`, `max_inflight`, and `mem_budget` prevent unbounded source/object buffering.
   - Drain-first scheduling prioritizes `codegen -> link_ready -> linked` ahead of `queued -> reading`, pausing upstream reads (`backpressure_stalls`) before exhausting host RSS.
6. **Per-Task Parser Arenas / TLS (`ParseContext`):**
   - To make `fibers_per_process >= 2` thread/fiber-safe inside one process without spawning `--parse-shard` children, the 199 module-global flat AST pools (`10.frontend/core/{types,ast_stmt,_Ast/decl_nodes,_AstExpr/nodes}.spl`) migrate behind a fiber-owned `ParseContext` arena; until every frontend call site passes `ParseContext`, the frontend parse slot acts as a scoped single-fiber gate while `reading`, `hir_mir`, `codegen`, and `linked` overlap across fibers.
7. **Cross-Platform Async I/O (`nogc_async_unified_backend` + `SimpleRing<Op, Cpl>`):**
   - Host I/O uses `nogc_async_mut` over `FiberIoReactorV1` (`io_uring` on Linux, `IOCP` on Windows, bounded software ring fallback via `SimpleRing<Op, Cpl>`), never blocking the scheduler thread on unrelated pending reads or archive loads.
8. **Transient-Scope & Env-Guard Safety:**
   - Zero module-global lazy array caches (`var cache: [...] = []`).
   - Zero direct `rt_env_get` / `rt_process_run` calls in `src/app/buildrunner/`.