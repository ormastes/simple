# Architecture: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Status:** Active  
**Branch:** `work/carbon-fiber-compiler-20261208` (`release/1.0.0`)  
**Research:** [carbon_fiber_launchable_compiler_2026-12-08.md](../01_research/local/carbon_fiber_launchable_compiler_2026-12-08.md)  
**Detail Design:** [carbon_fiber_launchable_compiler.md](../05_design/carbon_fiber_launchable_compiler.md)

---

## 1. MDSOC Boundaries & Layering

The Carbon Fiber-Launchable Compiler preserves strict MDSOC separation between the **BuildRunner orchestration surface** (`src/app/buildrunner/`), the **common pure-Simple task/fiber scheduler** (`simple_common`: `src/lib/common/task_runner/fiber_scheduler.spl`), and the **compiler packs** (`compiler_front`, `compiler_hir`, `compiler_mir`, `compiler_codegen`, `compiler_driver`):

```mermaid
flowchart TD
    BR["BuildRunner Launcher (src/app/buildrunner/compiler_fiber_launcher_v1.spl)"] --> Sizer["Fibers-Per-Process Sizer (default=2 | explicit N | auto)"]
    BR --> Pipe["ByteTokenPipelineV1 & FiberSchedV1 (std.common.task_runner.fiber_scheduler)"]
    BR --> Prof["CPU / File-IO / Wait / Arena Profiler -> SDN Receipt"]
    Pipe --> F0["Fiber 0: CompilerFiberContextV1 (1 source -> .o, 0 child spawns)"]
    Pipe --> F1["Fiber 1: CompilerFiberContextV1 (1 source -> .o, 0 child spawns)"]
    F0 --> Commit["Parent-Authoritative Deterministic Commit (unit_id order)"]
    F1 --> Commit
```

### Layering Rules
1. **Zero Duplication of Sibling Adapters:** `compiler_fiber_launcher_v1.spl` composes `ByteTokenPipelineV1`, `PipelineUnitV1`, `CarbonProcessPoolConfigV1`, and `FiberSchedV1` directly from `std.common.task_runner.fiber_scheduler` and reuses `CompilerServiceUnitV1` / `CompilerServiceArtifactV1` / `CompilerServiceDiagnosticV1` from `std.common.task_runner.compiler_service`. It never duplicates `compiler_service_adapter.spl` or `async_build_compiler_linker_v1.spl`.
2. **Zero Direct `rt_*` Calls:** All time/env/IO interactions stay at the caller or canonical `app.io.*` facade boundary; the launcher core is pure deterministic Simple (`0` `extern fn rt_*` declarations).
3. **Zero Carbon Pack & Slim-Core Impact:** Lives exclusively in `src/app/buildrunner/`, leaving `config/build/carbon_lib_packs.sdn`, `src/compiler/**`, `src/lib/**`, and `src/app/cli/main.spl` untouched.

---

## 2. Per-Fiber Context (`CompilerFiberContextV1`) & Fiber-Scoped Transient Arena

To replace process-global state in follow-up compiler lanes and model safe fiber execution in BuildRunner today, every compile fiber owns an isolated `CompilerFiberContextV1`:

| Field / Region | Legacy Process-Global Blocker | Fiber-Isolated Replacement Contract |
|---|---|---|
| **Frontend parse state** | `199` module-level AST pools + `ParseContext` cooperative swap + `30` `SIMPLE_BOOTSTRAP_*` env keys (`ParseEnvState`) | Per-fiber `parse_ctx_id` / `CompilerFiberContextV1` holding isolated pool/lexer/parser handles; zero OS `env_set` writes inside fibers. |
| **Transient scratch arena** | Process/thread-global `rt_transient_array_scope_{begin,pause,end}` + `rt_session_heap_begin` | **Fiber-scoped transient arena lease** (`arena_scope_id`, `arena_budget_bytes`, `arena_peak_bytes`): a fiber MUST pause/end or swap its scoped arena before yielding across stage boundaries so unpromoted scratch bytes never leak into another fiber's context. |
| **Driver HIR & AOP caches** | `driver_hir_cache.spl` (~38 `var`s) & private `_aop_match_driver_state_v1` | Read-only immutable snapshots shared across fibers (`frozen` input); per-fiber local metrics/warnings accumulated in fiber-owned outputs and merged by the parent. |
| **Unit execution** | `native_file_worker_v1.spl` spawning child processes (`SIMPLE_FILE_WORKER_UNIT=1`) | **Single-process multi-fiber assignment (`unit_subprocess_spawns == 0`):** `1 source file -> .o` executes inside `1` fiber slot within the parent BuildRunner process using `ByteTokenPipelineV1` stage overlap (`READ -> PARSE_IFACE -> SEMANTIC_SCC -> LOWER_CODEGEN -> ASYNC_WRITE`). |

---

## 3. Single-Process Multi-Fiber Assignment vs. `K x M` Pool

- **Default Single-Process Multi-Fiber (`1 x resolved_fibers`):**
  - Resolves `fibers_per_process` via `resolve_fibers_per_process_v1`:
    - `default`: **`2`** (`DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 = 2`, safe conservative ceiling while per-fiber arena shrinking is in progress),
    - `explicit`: user-supplied `N >= 1` (`--fibers-per-process=<N>` or `SIMPLE_COMPILER_FIBERS=<N>`, fail-closed on invalid values, optional RAM clamp),
    - `auto`: mathematical `compute_optimal_fibers_per_process_v1` driven by `(cores, avail_ram_bytes, per_fiber_peak_bytes, cpu_us, io_us, wait_us)`.
  - Assigns each compile unit (`1 source file -> .o`) to a fiber slot inside `ByteTokenPipelineV1` (`workers = resolved_fibers`, `io_concurrency = recommendation.io_fibers`) with **`unit_subprocess_spawns == 0`**.
- **Optional `K x M` Pool Bridge:** Exposes `carbon_pool_config_for_recommendation_v1(pool_size, rec)` returning `CarbonProcessPoolConfigV1` with `fibers_per_process = rec.compile_fibers` so multi-process crash-isolated pools reuse the exact same sizer decision.

---

## 4. Deterministic Parent-Authoritative Commit (`parallel-ownership`)

Following `C:\dev\simple\.agents\skills\parallel-ownership\SKILL.md`:
1. **Immutable Input + Fiber-Created Output:** Each fiber receives an immutable `CompilerServiceUnitV1` descriptor + assigned `fiber_id` and produces an owned `CompilerFiberUnitOutcomeV1` (output artifact, diagnostics, and `CompilerFiberProfileV1` timing/arena telemetry). Fibers never mutate shared output lists or caches directly.
2. **Bounded Transport & Cancellation Cleanup:** `ByteTokenPipelineV1` bounds inflight memory and byte tokens (`max_total_byte_tokens`); mid-flight failure or cancellation triggers `pipeline_cancel_cleanup_v1`, zeroing all reservations and releasing handles before returning.
3. **Parent-Authoritative Validation & Deterministic Sort:** After all fibers complete (regardless of completion order), the parent launcher validates every fiber outcome against the input unit manifest, commits artifacts and diagnostics in canonical sorted `(unit_id, output_path)` order, aggregates `CompilerFiberProfileV1` totals, and emits a deterministic SDN receipt.