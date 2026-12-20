# Local Research: Carbon Fully Async BuildRunner + Compiler + Linker Pipeline Audit

**Date:** 2026-12-08
**Baseline:** `origin/release/1.0.0` (`81ab75a8ce9b`)
**Scope:** Synchronous blocking seams and multi-process stage-splitting violations across `src/app/buildrunner/`, `src/lib/scv/`, `src/compiler/10.frontend/`, `src/compiler/20.hir/`–`60.mir_opt/`, `src/compiler/70.backend/`, `src/compiler/80.driver/`, and `src/lib/common/task_runner/`.

---

## 1. Mandatory Single-Process / Single-Fiber `source -> .o` Invariant

> **Rule:** One source file to `.o` (`read -> parse -> HIR -> MIR -> codegen -> emit_obj`) **MUST** be executed in a single OS process / single fiber by default in every situation (`unit_subprocess_spawns == 0`, `subprocesses_spawned_for_single_file == 0`).

- Direct CLI, BuildRunner, TestRunner, and multi-file parallel builds MUST NOT split parse, HIR, MIR, codegen, and object emission across separate child processes per stage or per single-file unit by default.
- External worker splitting is **opt-in / explicit memory-guard fallback ONLY** (for example `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` or explicit memory-cap fallback), never the default for 1 source file -> `.o`.
- Multi-fiber process concurrency (`fibers_per_process`) defaults to **`default` = `2`** compiler fibers per process (with explicit integer `N >= 1` or `auto` supported), where each fiber owns one complete `source -> .o` pipeline end-to-end inside the process.

---

## 2. Audit of Synchronous Blocking Seams & Stage-Splitting Violations

### 2.1 BuildRunner & CompilerServiceAdapter (`src/app/buildrunner/`)

| File / Symbol | Observed Behavior | Blocking / Process-Split Impact |
|---|---|---|
| `src/app/buildrunner/compiler_service_adapter.spl` (`compiler_service_buildrunner_execute_v1`, `compiler_service_execute_pipelined_v1`) | `compiler_service_execute_pipelined_v1` drives `ByteTokenPipelineV1` via synchronous `stage_fn(req.units[u_idx], st)` inside `round_inflight`, and `compiler_service_buildrunner_execute_v1` uses blocking `file_read`, `file_atomic_write`, and `file_append` for `journal.sdn` / `journal.events.wal` / `verified_repeat.sdn`. | Stage callbacks block the caller turn synchronously; no streaming handoff from `emit_obj` (`link_ready`) into linker admission without waiting for the entire unit batch; no `fibers_per_process` (`default=2` / `explicit N` / `auto`) or `unit_subprocess_spawns == 0` telemetry tracking. |
| `src/app/buildrunner/cli_files_v1.spl` (`builder_cli_hash_outputs_v1`, `builder_cli_input_error_v1`) | Calls synchronous `file_hash_sha256`, `file_is_regular_no_follow`, `file_copy`, `file_publish_noreplace`. | Blocks BuildRunner coordination loop during input validation and output hashing instead of overlapping via `FiberIoReactorV1`. |
| `src/app/buildrunner/scv_session_v1.spl` (`build_runner_scv_session_open_v1`, `build_runner_scv_task_context_v1`) | Calls synchronous `file_read_regular_no_follow_bounded`, `sha256_text`, and `read_only_file_view_read_beneath_bounded_v1` sequentially per task. | Serializes SCV session validation and witness verification on the runner thread. |

### 2.2 SCV (`src/lib/scv/`)

| File / Symbol | Observed Behavior | Blocking Impact |
|---|---|---|
| `src/lib/scv/compile_snapshot.spl`, `compile_source_inventory.spl` | Synchronous snapshot/witness reads and sequential inventory digest validation. | Prevents overlapped async source pre-reading (`reading` stage) with earlier units already in `parsing` / `hir_mir` / `codegen`. |

### 2.3 Frontend 199-Global AST Parser Pools (`src/compiler/10.frontend/core/`)

| File / Symbol | Observed Behavior | Blocking / Concurrency Impact |
|---|---|---|
| `src/compiler/10.frontend/core/types.spl`, `core/_Ast/decl_nodes.spl`, `core/_AstExpr/nodes.spl`, `core/ast_stmt.spl`, `core/flat_pool_codec.spl` | `rg -n "^var "` across those four core AST files confirms **199 module-level `var` pool globals** (with `build_runner_fiber_scheduler_v1.md` §9.1 noting 603 module-scope `var`s across `10.frontend` including `lexer.spl`, `parser.spl`, `module_state.spl`, and `_FlatAstBridge/module_assembly.spl`). `flat_pool_codec.spl` (`FLAT_POOL_CODEC_VERSION = "spl-flatpool-v19-aspect-owner-declaration-intent-manifest-v1"`) serializes/restores these module-global arrays per file via `reset_all_pools()`. | Because AST pools are process-global mutable arrays, two fibers in the same OS process cannot run `parse` concurrently without corrupting pool indices unless given per-task/per-fiber `ParseContext` arenas or serialized at a single-fiber parse gate. This was the historical reason `driver_parse_shard_entry.spl` spawned child processes (`--parse-shard` / `--parse-fibers`). |

### 2.4 Driver Per-File Worker & Shard Splitting (`src/compiler/80.driver/`)

| File / Symbol | Observed Behavior | Violation of Single-Process/Fiber `source -> .o` Default |
|---|---|---|
| `src/compiler/80.driver/driver_build/native_file_worker_v1.spl` (`NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"`, `NATIVE_FILE_WORKER_UNIT_ENV_V1 = "SIMPLE_FILE_WORKER_UNIT"`, `native_build_carbon_pool_config_v1`) | Spawns child processes per compile unit (`SIMPLE_FILE_WORKER_UNIT=1` + `--hir-shard` / `--mir-shard` + `SIMPLE_MIR_SHARD_LINK` final link worker), and under `SIMPLE_FILE_WORKERS=0` splits compilation across separate `--parse-shard`, `--hir-shard`, and `--mir-shard` child processes. | Spawning one OS subprocess per stage or per single-file unit violates `unit_subprocess_spawns == 0`. Even when `CarbonProcessPoolV1` is used for multi-file builds (`fibers_per_process` default `2`), each single file's `read -> parse -> HIR -> MIR -> codegen -> emit_obj` MUST run inside a single fiber in one process (`unit_subprocess_spawns == 0`). |
| `src/compiler/80.driver/driver_parse_shard_entry.spl` (`driver_run_parse_shard`, `_driver_run_parse_fibers`) | Runs a dedicated `--parse-shard` or `--parse-fibers=i/n` child process solely to warm the frontend parse cache before HIR/MIR children run. | Introduces a cross-process parse phase barrier and extra driver initialization/source-load overhead for single-file and multi-file builds. |
| `src/compiler/80.driver/driver_build/direct_fast_path_v1.spl` (`direct_fast_path_decide_v1`) | Routes small closures (`<= 4` modules, `<= 262144` bytes) to `direct-in-process`, but routes larger closures (`closure-above-threshold` or `--threads > 1`) to `worker-pool` subprocesses. | Above 4 modules it falls back to multi-process worker spawning instead of an in-process async multi-fiber pipeline (`fibers_per_process = 2` default, `N >= 1`, `auto`). |

### 2.5 HIR / MIR Lowering & Codegen Temp `.o` File Reads (`src/compiler/20.hir/`–`70.backend/`)

| File / Symbol | Observed Behavior | Blocking / Temp-Disk I/O Impact |
|---|---|---|
| `src/compiler/80.driver/driver_aot_pipeline.spl`, `driver_hir_cache.spl` | HIR/MIR lowering performs synchronous cache probes (`file_exists` / `file_read`) and cross-module surface lookups. | Blocks lowering fiber instead of yielding/parking on async `IO_CACHE` / single-flight TLDR future. |
| `src/compiler/70.backend/codegen.spl:833-847` (`aot_compile_to_bytes`) | Emits Cranelift object to temp file `{_get_temp_dir()}/simple_cl_{mir.name}.o`, then calls synchronous `rt_file_read_bytes(tmp_path)` and `rt_file_delete(tmp_path)`. | Round-trips emitted `.o` bytes synchronously through filesystem + `rt_file_read_bytes` instead of in-memory buffer / `MappedWriter` handoff to `link_ready`. |
| `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl:156-174` (`cranelift_emit_and_read_object_bytes`) | Emits to `cranelift_temp_object_path(module_name)`, synchronously calls `cranelift_file_read_bytes(output_path)` (`rt_file_read_bytes`), and deletes temp file. | Same synchronous write-then-reread `.o` seam on every module. |
| `src/compiler/70.backend/backend/llvm_backend_tools.spl:680,951` & `llvm_native_link_runtime_owner.spl:108,167` | Synchronously reads `obj_path` / `staged_obj_path` via `rt_file_read_bytes` / `file_read_bytes`. | Blocks codegen/link transition on synchronous disk reads. |

### 2.6 Internal Linker: Windows PE/COFF vs Linux ELF (`src/compiler/70.backend/linker/`)

| File / Symbol | Observed Behavior | Blocking / Cross-OS Impact |
|---|---|---|
| `src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl:1540-1632` (`internal_link_native_read_i64`, `internal_link_simpleos`, `internal_link_native`) | Synchronously reads every `.o` and `.a` sequentially via `file_read_bytes(path)` and widens `[u8]` to `[i64]` in a tight loop before invoking `elf_link_with_operations` / `elf_boot_link_archives_policy`. | Blocks link start until all objects exist on disk and are sequentially read + widened; no streaming admission of `link_ready` object bytes as fibers finish `emit_obj`. |
| `src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl:3226-3385` (`link_native_windows_with_engine`) | When `SIMPLE_LINKER=internal`, runs `coff_link_amd64_retained_image_policy_full` / `coff_link_arm64_retained_image_policy_full` after synchronously reading all `.obj`/`.lib` inputs via `file_read_bytes` (`lines 3250, 3314, 3361`) and iterating `/DEFAULTLIB` closure up to 64 times. Without `internal`, spawns external `lld-link` or MinGW `clang`. | External `lld-link` / `clang` spawn adds process startup + full `.obj` disk read penalty; internal PE/COFF path still awaits a whole-build barrier and synchronous `file_read_bytes` per object/archive instead of incremental archive index pre-warming + streaming `link_ready` intake. |
| `src/compiler/70.backend/linker/internal_elf_hosted_target.spl` | Pure target/sysroot validation for `linux`/`freebsd` (`x86_64`, `aarch64`, `riscv64`). | Already pure and non-blocking (`0` I/O); directly reusable inside resident async linker admission. |

---

## 3. Synthesis & Design Requirements Derived

1. **Single-Process / Single-Fiber `source -> .o` Default (`REQ-CA-007`):** Every single-file pipeline (`queued -> reading -> parsing -> hir_mir -> codegen -> link_ready`) runs inside one OS process and one fiber with `unit_subprocess_spawns == 0`.
2. **Configurable `fibers_per_process`:** Support `default` (`2` compiler fibers per process), explicit integer `N >= 1`, and `auto` (bounded by host workers / memory / byte tokens), recorded in SDN receipts as `fiber_mode` and `resolved_fibers_per_process`.
3. **Streaming Compile -> Link Readiness:** As soon as any unit transitions `codegen -> link_ready`, the resident linker stage marks its object buffer/handle ready without blocking on unrelated slow reads or spawns.
4. **Bounded Backpressure & Parent-Authoritative Commit:** Reuse `std.common.task_runner.fiber_scheduler` (`ByteTokenPipelineV1`, `FiberSchedV1`) with bounded byte tokens, explicit cancellation cleanup, and deterministic unit-ID-sorted commit ledger + SDN receipt emission.
5. **No Lazy Module-Global Caches & No Env/Process Guard Violations:** Keep all state inside value structs (`AsyncPipelineStateV1` / `ByteTokenPipelineV1`); zero module-global lazy array caches; zero direct `rt_env_get`/`rt_process_run` calls.