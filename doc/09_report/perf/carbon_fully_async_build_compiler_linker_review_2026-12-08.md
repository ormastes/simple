# Formal Carbon Review: Fully Async BuildRunner + Compiler + Linker Pipeline

**Date:** 2026-12-08
**Target Branch:** `release/1.0.0`
**Reviewed Artifacts:**
- `doc/01_research/local/carbon_fully_async_build_compiler_linker_2026-12-08.md`
- `doc/03_plan/compiler/perf/carbon_fully_async_build_compiler_linker_plan_2026-12-08.md`
- `doc/03_plan/agent_tasks/carbon_fully_async_build_compiler_linker.md`
- `doc/04_architecture/carbon_fully_async_build_compiler_linker.md`
- `doc/05_design/carbon_fully_async_build_compiler_linker.md`
- `src/app/buildrunner/async_build_compiler_linker_v1.spl`
- `test/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.spl`
- `doc/06_spec/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.md`

---

## 1. Review Verdict

**VERDICT: PASS (Carbon-Compliant)**

All mandatory architectural, Carbon 16-pack DAG/semver, slim-core closure, `parallel-ownership`, transient-scope, cross-OS portability, single-fiber `source -> .o` (`unit_subprocess_spawns == 0`), and `fibers_per_process` (`default = 2` | `explicit N >= 1` | `auto`) checks pass with zero blocking issues.

---

## 2. Carbon 16-Pack DAG, Semver & ABI Audit

| Check | Result | Evidence |
|---|---|---|
| `config/build/carbon_lib_packs.sdn` untouched | **PASS** | `0` edits to `config/build/carbon_lib_packs.sdn` |
| Dependency DAG cycles | **PASS (`0` cycles)** | `scripts/build/build-carbon-libs.shs --check-versions`: `16/16` packs valid, `0` cycles |
| Unintended semver / ABI bumps | **PASS (`0` bumps)** | New module lives in app leaf `src/app/buildrunner/async_build_compiler_linker_v1.spl` and consumes existing `std.common.task_runner.*` contracts (`simple_common` `1.9.0`) without modifying any library pack |
| Slim-core closure neutrality | **PASS (`+0` modules)** | Neither `src/app/cli/main.spl` (`CLI_MAIN_CLOSURE_CEILING = 1669`) nor `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` imports `src/app/buildrunner/async_build_compiler_linker_v1.spl` |

---

## 3. Mandatory Invariant Checks

### 3.1 Single-Process / Single-Fiber `source -> .o` Default (`REQ-CA-007`)

- **Check:** Does every `source -> .o` unit (`queued -> reading -> parsing -> hir_mir -> codegen -> link_ready`) execute in a single OS process and single fiber by default (`unit_subprocess_spawns == 0`), with external worker splitting opt-in only?
- **Result:** **PASS** — `AsyncBuildConfigV1` defaults `allow_external_worker_split: false`, forbids per-stage/per-file subprocess spawning in default mode, and enforces `unit_subprocess_spawns == 0` across every committed unit and in the SDN receipt.

### 3.2 Configurable `fibers_per_process` (`default` = `2`, `explicit N >= 1`, `auto`)

- **Check:** Are all three `fibers_per_process` modes supported and recorded in SDN receipts with `default = 2`?
- **Result:** **PASS** — `async_resolve_fibers_per_process_v1` resolves `"default"` -> `2`, `"explicit"` -> `N >= 1` (rejecting `< 1`), and `"auto"` -> bounded host-capacity value `>= 1`, recording both `fiber_mode` and `resolved_fibers_per_process` in `AsyncBuildOutcomeV1` and the SDN receipt.

### 3.3 `parallel-ownership` & Deterministic Parent-Authoritative Commit

- **Check:** Are inputs immutable/scoped, backpressure bounded, cancellation clean, and commits deterministic?
- **Result:** **PASS** — Fibers operate over immutable `AsyncBuildUnitSpecV1` descriptors; `ByteTokenPipelineV1` enforces `max_byte_tokens`, `mem_budget`, and `max_inflight`; `async_pipeline_cancel_v1` releases 100% of held tokens, memory, and handles; `commits` and SDN receipt rows are parent-committed in deterministic lexicographic `unit_id` order regardless of completion order.

### 3.4 Transient-Scope, Env/Process Guard & Cross-OS Portability

- **Check:** Zero lazy module-global arrays, zero direct `rt_env_get`/`rt_process_run`, and cross-OS PE/COFF + ELF linker parity?
- **Result:** **PASS** — `async_build_compiler_linker_v1.spl` has `0` module-global mutable arrays, `0` direct `rt_env_*`/`rt_process_*` calls (`direct-env-runtime-guard.shs --working` and `--staged` PASS), and models both `internal:coff` (Windows PE/COFF) and `internal:elf` (Linux/FreeBSD ELF) streaming `link_ready -> linked` admission.

---

## 4. Risk Register

| ID | Risk | Severity | Mitigation | Status |
|---|---|---|---|---|
| `R-CA-01` | 199 module-global AST pools in `10.frontend/core/` prevent concurrent in-process parsing across `>= 2` fibers without `ParseContext` isolation | Medium | `default` `fibers_per_process = 2` overlaps I/O, HIR/MIR, codegen, and linking immediately while `ParseContext` migration (`CA-W3` follow-up) removes global parse pools | Tracked |
| `R-CA-02` | Temp `.o` file write+read round-trips in `codegen.spl` / `cranelift_codegen_adapter.spl` / `llvm_backend_tools.spl` add disk latency | Medium | Streaming `link_ready` contract accepts in-memory/handle `.o` descriptors now; `CA-W4` follow-up wires `MappedWriter` directly | Tracked |
| `R-CA-03` | `native_file_worker_v1` / `--parse-shard` legacy paths still exist for opt-in fallback | Low | Explicitly quarantined as opt-in/memory-guard fallback only; `AsyncBuildConfigV1` refuses external split in default mode (`unit_subprocess_spawns == 0`) | Mitigated |