# Carbon Plan: Fully Async BuildRunner + Compiler + Linker Pipeline

**Date:** 2026-12-08
**Target Branch:** `release/1.0.0`
**Research Baseline:** [carbon_fully_async_build_compiler_linker_2026-12-08.md](../../../01_research/local/carbon_fully_async_build_compiler_linker_2026-12-08.md)
**Carbon Pack Manifest:** [carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn)

---

## 1. Strategic Objective & Mandatory Invariant

Deliver a unified, **fully async BuildRunner + Compiler + Linker pipeline** aligned with Carbon's Data-Oriented Design (DOD), `parallel-ownership` deterministic parent-authoritative commit, and `nogc_async_unified_backend` (`SimpleRing<Op, Cpl>` + `FiberSchedV1` / `ByteTokenPipelineV1`).

### Mandatory Invariant (Zero Default Subprocess Split)

> **One source file to `.o` (`read -> parse -> HIR -> MIR -> codegen -> emit_obj`) MUST be executed in a single OS process / single fiber by default in every situation (`unit_subprocess_spawns == 0`).**

- Direct CLI, BuildRunner, TestRunner, and multi-file parallel builds MUST execute each `source -> .o` unit inside a single fiber in the resident process by default.
- Separate child processes per compiler stage (`--parse-shard`, `--hir-shard`, `--mir-shard`) or per single-file unit (`SIMPLE_FILE_WORKER_UNIT=1`) are **never** spawned by default; external worker splitting is strictly opt-in / explicit memory-guard fallback only.
- Process-level fiber concurrency `fibers_per_process` is configurable as:
  - **`default`**: **`2`** compiler fibers per process (safe default balancing throughput and memory while frontend `ParseContext` isolation finishes),
  - **explicit integer `N >= 1`**, or
  - **`auto`**: bounded dynamically by host workers and `ByteTokenPipelineConfigV1` limits.

---

## 2. Mapping to Carbon's 16 Library Packs

`config/build/carbon_lib_packs.sdn` (`schema: simple.carbon-lib-packs/v1`) defines 16 packs in a strict acyclic DAG. This plan introduces **zero** new dependency cycles, **zero** unintended semver/ABI bumps, and **zero** edits to `carbon_lib_packs.sdn`.

| Phase | Scope | Carbon Pack / App Surface | Cycle & Semver Impact |
|---|---|---|---|
| **Phase 1: Async Orchestrator & Receipt (`CA-W1`, `CA-W2`)** | Implement `src/app/buildrunner/async_build_compiler_linker_v1.spl` over `std.common.task_runner.fiber_scheduler` and `compiler_service`. Add `fibers_per_process` (`default=2 \| explicit N \| auto`), streaming `link_ready -> linked`, `unit_subprocess_spawns == 0`, deterministic parent-authoritative commit, cancellation cleanup, and SDN receipts. | `src/app/buildrunner/` (app leaf; depends downward on `simple_common` only) | `0` pack edits, `0` cycles, `0` slim-core closure delta |
| **Phase 2: Frontend `ParseContext` Isolation (`CA-W3`, future wave)** | Encapsulate the 199 core AST pool globals (`10.frontend/core/{types,ast_stmt,_Ast/decl_nodes,_AstExpr/nodes}.spl`) + lexer/parser state into per-fiber `ParseContext` arenas so `fibers_per_process >= 2` runs lock-free concurrent parsing in one process. | `compiler_front` (`1.1.0`) | Deferred follow-up; explicit ABI bump only when `ParseContext` lands |
| **Phase 3: In-Memory `.o` Streaming & Async Reactor (`CA-W4`, future wave)** | Eliminate temp-file `rt_file_read_bytes` round-trips in `codegen.spl` / `cranelift_codegen_adapter.spl` / `llvm_backend_tools.spl`; feed `MappedWriter` / byte slices directly to `internal_link_native` (ELF) and `coff_link_*` (PE/COFF) while `FiberIoReactorV1` overlaps disk/archive reads. | `compiler_codegen` (`1.2.0`), `simple_nogc_async_mut` (`1.9.0`) | Deferred follow-up; preserves DAG `compiler_driver -> compiler_codegen -> compiler_mir -> compiler_hir -> compiler_front -> simple_common` |
| **Phase 4: SPipe System Verification & Carbon Gate (`CA-W5`)** | Executable SPipe spec `test/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.spl` covering `REQ-CA-001`..`REQ-CA-007` + manual doc under `doc/06_spec/03_system/compiler/build_perf/`. | `test/03_system/compiler/build_perf/`, `doc/06_spec/` | `0` `.spl` under `doc/06_spec/`; Carbon `16/16` PASS; env guard PASS |

---

## 3. Slim-Core Closure Neutrality & Parallel Ownership Discipline

- **Slim-Core Closure Neutrality:** All new orchestration code lives in `src/app/buildrunner/async_build_compiler_linker_v1.spl`, which is NOT imported by `src/compiler/80.driver` or `src/app/cli/main.spl`. `CLI_MAIN_CLOSURE_CEILING` (`1669`) and `DEFAULT_COMPOSITION_CLOSURE_CEILING` (`26`) remain untouched (`+0` modules).
- **Deterministic Parent-Authoritative Commit (`parallel-ownership`):**
  1. Each fiber receives immutable unit inputs (`unit_id`, `source_path`, `source_digest`, `est_bytes`, `dependencies`) and produces child-local stage results.
  2. The parent orchestrator validates base state, enforces bounded byte-token & max-inflight admission, checks dependency/linker readiness, and commits artifacts + ledger entries in deterministic canonical order (`unit_id` lexicographic order), independent of fiber completion order.
  3. Cancellation (`cancel_after_steps` or mid-flight failure) invokes `pipeline_cancel_cleanup_v1`, zeroing held byte tokens, inflight counts, and handles while marking unlinked units `cancelled` without corrupting already-committed state.