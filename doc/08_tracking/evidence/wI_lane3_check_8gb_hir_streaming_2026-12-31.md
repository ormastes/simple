# Wave I Lane 3 Evidence: `simple check` Streaming Surfaces & Non-Target Dependency HIR Residency

- **Bug ID:** `check_of_compiler_file_needs_over_8_gb_2026-12-31`
- **Status transition:** `open` -> `verification_pending`
- **Base commit:** `3e0aac3cb2f12b07a1a7b3073b310bd7f52b2172` (`origin/release/1.0.0`)
- **Branch:** `work/rel100-wI-lane3-check-8gb-hir-streaming`
- **Date:** 2026-12-31
- **Pack version bump:** `compiler_driver` `1.157.0` -> `1.158.0` (`config/build/carbon_lib_packs.sdn`)

## Root Cause

Live Phase-profile tracing of admitted Stage-2 (`dd0885fbdaac8929d54461ffecd251de727bc3744d68e81b4edc5e4f0543880f`) on `simple check` and inspection of `src/compiler/80.driver/` identified four compounding retention sources when checking a single file with a large import closure (e.g. `src/compiler/20.hir/hir_lowering/statements.spl`, 368 modules):

1. **Retained Phase-2 ASTs (`carrier=modules`):** `driver_streaming_surface_route()` in `src/compiler/80.driver/driver_phase_gates.spl` only admitted `CompileMode.Check` onto the streaming surface route when `SIMPLE_TLDR_IMPORTS=1`. Plain `simple check <file.spl>` therefore returned `0`, causing Phase 2 (`driver_source_parse_retained.spl`) to retain full `ParserModule` ASTs for all 368 modules in `self.ctx.modules` alongside HIR in the no-GC runtime.
2. **Unused AOT native cache indexes:** Phase 1 (`driver_source_pipeline_loading.spl`) built `native_source_interface_index_v1` across all 368 sources and Phase 2 built `native_module_input_fact_snapshots_v1`, even though `CompileMode.Check` stops after Phase 3 and never emits native object capsules.
3. **Full HIR body retention for all 367 imported dependencies:** Phase 3 (`driver_hir_pipeline_lowering.spl`) promoted full `HirModule` function bodies and unpruned `SymbolTable` containers for every imported dependency out of the per-file transient heap scope into the permanent no-GC heap, and on the retained path even re-parsed every non-entry module via `lower_retained_reparsed_source_v1`.
4. **Cold-miss body dropping gated on HIR cache store:** Even on the streaming path, `lower_streaming_surface_source()` only ran `hir_module_interface_only_v1()` + `hir_cache_prune_projected_interface_v1()` when `miss_cache_stored` was true (because MIR shard workers reload claimed bodies from the HIR cache). Plain `simple check` never reloads dependency bodies for MIR and runs with HIR cache disabled by default, so non-target dependency bodies were never dropped.

## Fix Summary (Strictly in `src/compiler/80.driver/`)

- `src/compiler/80.driver/driver_streaming_surface_policy.spl`: Added pure policy predicate `driver_check_streaming_surface_requested_values()` enabling per-file streaming surfaces for plain `CompileMode.Check` with explicit `input_files`, while preserving the retained route for snapshot-rooted TLDR cold oracles, `collection-plan-explain-mir`, coverage, MC/DC, VHDL, empty inputs, and explicit `SIMPLE_CHECK_STREAMING_HIR=0` opt-out.
- `src/compiler/80.driver/driver_phase_gates.spl`: Wired `driver_check_streaming_surface_requested_values()` into `driver_streaming_surface_route()` and added `driver_check_source_is_target_v1()` matching explicit `input_files` against SCV-rewritten snapshot paths, authored paths, canonical paths, and single-entry fallback.
- `src/compiler/80.driver/driver_mir_shard_hir_residency_v1.spl`: Added isolated per-Check-run residency policy and telemetry (`CHECK_INTERFACE_HIR_ENV_V1`, `check_mode_hir_residency_refusal_v1`, `check_mode_row_interface_only_v1`, `check_mode_hir_residency_reset_v1`, `check_mode_hir_residency_note_v1`, `check_mode_hir_residency_*_v1`), keeping `mir_shard_hir_residency_armed_v1()` and `hir_residency_any_armed_v1()` completely untouched.
- `src/compiler/80.driver/driver_source_pipeline_loading.spl` & `src/compiler/80.driver/driver_source_parse_streaming.spl`: Skipped unused `native_source_interface_index_v1` and `native_module_input_fact_snapshots_v1` construction in `CompileMode.Check` (except `collection-plan-explain-mir`).
- `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`:
  - Extended `lower_streaming_surface_source()` with `drop_bodies_without_cache: bool = false` so non-target Check dependencies drop ordinary function bodies (`hir_module_interface_only_v1(..., true)`), prune dead-weight and unused foreign-callable symbol replicas (`hir_cache_prune_projected_interface_v1(..., true, true)`), and call `lowering.symbols.reset_module()` **inside the per-file transient scope before `rt_transient_heap_promote(hir_module)`**, even when the HIR cache is off.
  - Preserved MIR shard cold-path store guard verbatim (`if miss_cache_stored: ... elif drop_bodies_without_cache: ...`).
  - Deferred Check target typechecking in `lower_and_check_streaming_surfaces_impl()` until after the lowering loop so target file(s) observe 100% of imported dependency interfaces in `phase_hir_modules`, then ran full typecheck, param-write, safety, any-escape, enum-contract, and critical-alloc-closure passes on explicit Check target modules (plus NoGC admission and layout/AOP validation across the closure).
  - Applied matching non-target dependency interface-only projection and Phase-2 AST reuse in the retained fallback (`lower_retained_in_open_scope_v1` / `lower_and_check_retained_owner_impl`) when `SIMPLE_CHECK_STREAMING_HIR=0`.

## Verification Results

### New Reproducer & Prevention Specs (`--mode=interpreter`)
Runner: `SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple` (`sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)

| Spec | Result | Executed | Duration |
|---|---|---|---|
| `test/01_unit/compiler/driver/check_single_file_streaming_hir_repro_spec.spl` | PASS | 3/3 | 49.7s |
| `test/01_unit/compiler/driver/check_single_file_streaming_hir_prevention_spec.spl` | PASS | 6/6 | 61.2s |

### Existing Driver Streaming/Check Regression Specs (`--mode=interpreter`, sequential)

| Spec | Result | Executed |
|---|---|---|
| `test/01_unit/compiler/driver/low_memory_streaming_request_spec.spl` | PASS | 4/4 |
| `test/01_unit/compiler/driver/file_worker_mcdc_streaming_repro_spec.spl` | PASS | 1/1 |
| `test/01_unit/compiler/driver/file_worker_mcdc_streaming_prevention_spec.spl` | PASS | 3/3 |
| `test/01_unit/compiler/driver/retained_open_scope_source_texts_spec.spl` | PASS | 2/2 |
| `test/01_unit/compiler/driver/parse_shard_slim_entry_spec.spl` | PASS | 3/3 |
| `test/01_unit/compiler/driver/driver_hir_closure_decouple_spec.spl` | PASS | 3/3 |
| `test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` | PASS | 4/4 |

Note: `driver_hir_forbids_written_any_spec.spl` showed 4/5 (1 pre-existing mismatch: expects 5 calls to `forbid_written_any = driver_hir_forbids_written_any(` while `origin/release/1.0.0` already has 6; untouched by this lane).

### Baseline vs Post-Fix Residency Probe (5-module Check closure: 1 target + 4 deps, 21 functions)

Measured under `/usr/bin/time -v` via the Rust seed interpreter (`SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple run`):

| Metric | Baseline (`SIMPLE_CHECK_STREAMING_HIR=0 SIMPLE_CHECK_INTERFACE_HIR=0`) | Post-Fix (Default) |
|---|---|---|
| Streaming route | `0` (retained) | `1` (streaming) |
| Retained `ParserModule` ASTs after Phase 2 | `5` / 5 | `0` / 5 (-100%) |
| `hir_modules` count | `5` | `5` |
| Retained non-empty HIR function bodies | `21` / 21 | `1` / 21 (-95.2%) |
| Dropped non-target dependency bodies | `0` | `20` (all 20/20 dep bodies) |
| Residency counters | `hir_interface_only=0 hir_full=0 bodies_dropped=0` | `hir_interface_only=4 hir_full=1 bodies_dropped=20` |
| Interpreter process Max RSS | `4,416,064 kB` | `4,482,292 kB` |
| Wall clock (interpreter) | `1:59.40` | `2:36.96` |

**Honest measurement note:** Under the Rust seed interpreter, process RSS (~4.4 GB) is dominated by the Rust interpreter loading `src/compiler/80.driver/**` source modules and does not execute the native no-GC transient arena allocator (`rt_transient_array_scope_*` reclamation). Measuring live peak RSS on `simple check src/compiler/20.hir/hir_lowering/statements.spl` under an 8 GB cgroup cap requires rebuilding the self-hosted Stage-2 LLVM binary from a commit containing this driver change. For that reason, `check_of_compiler_file_needs_over_8_gb_2026-12-31` is advanced to `verification_pending` (not `closed`) with blocker `blk_stage2_rebuild_live_8gb_check`.
