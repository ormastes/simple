# Carbon Completion Plan — Spy Feature & Production Checked Interpreter (`release/1.0.0`)

**Date:** 2026-12-15 (KST)
**Target Branch:** `release/1.0.0` (synchronized at `44261e361f2`)
**Companion Replan:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)
**Handover Baseline:** [spy_sessions_and_sanitizers_handover_2026-12-11.md](../../../08_tracking/handover/spy_sessions_and_sanitizers_handover_2026-12-11.md)

---

## 1. Objective

Complete the Spy feature on `release/1.0.0` via SPipe, focusing on **production checked interpreter execution**:
1. Upgrade `SpyInterpPlanSnapshotV1` (`src/compiler/95.interp/spy_checked_dispatch_v1.spl`) to a mutable `class` and complete pre-effect checking in `MirInterpreter` (`src/compiler/95.interp/mir_interpreter.spl`) for pool generation/bounds, integer arithmetic overflow/div/shift (`Undefined`), uninitialized locals (`Memory`), required bounds checks (`@no_sanitize` non-suppressible), and masked SIMD gather.
2. Add a production HIR interpreter hook (`SpyHirInterpSessionV1` in `src/compiler/70.backend/backend/spy_hir_interp_hook_v1.spl` wired into `env.spl`, `interpreter.spl`, `interpreter_binop.spl`, `interpreter_places.spl`, `interpreter_calls.spl`) and a production MIR interpreter source runner (`src/app/compile/spy_mir_interp_runner_v1.spl`) so `simple spy run <file.spl>` drives real programs through both `mir_interpreter` and `hir_interpreter` (closing **Todo 1205**).
3. Wire all five spec-only modules from **Todo 1206** (`sanitize_attrs_v1`, `spy_broker_endpoint_v1`, `checked_native_pilot_v1`, `spy_variant_switch_v1`, `lsan_reachability_v1`) into their production owners without breaking `compiler_app_unit_deps.txt` or `compiler-sync-io-audit.shs`.
4. Fix **Todo 1208** in `src/lib/nogc_async_mut/sanitizer/tsan_fasttrack_v1.spl` by deep-cloning clock entry arrays in `tsan_ft_release_v1` / `_clock_set` and `shared_readers` in `_split_cells_for_range` so native Cranelift/LLVM builds cannot alias mutable arrays.
5. Qualify all Spy/sanitizer specs on pure-Simple binaries (`simple_selfhost` native-built tools + `simple_seed_fresh` differential), probe `driver_xray_policy.spl` (`Todo 1207`), reconcile Tracking v2 (§10) rows `1204–1208`, and land via reviewed PR onto `release/1.0.0`.

---

## 2. Carbon Zero-Duplication & DAG Placement Ledger

| Owner / Module | Carbon Pack | Unit (`compiler_app_unit_deps.txt`) | Responsibility | Unit-Graph & Sync-I/O Guarantee |
|---|---|---|---|---|
| `src/compiler/95.interp/spy_checked_dispatch_v1.spl` | `compiler_interp` | `c-interp` | `SpyInterpPlanSnapshotV1` class, route tracking, `@no_sanitize` enforcement, pre-effect `Add`/`Sub`/`Mul`/`Div`/`Rem`/`Shl`/`Shr`, uninit local, bounds, masked gather, pool checks | Consumes `std-rt-base` & `std-diagnostics` only; zero sync file I/O. |
| `src/compiler/95.interp/mir_interpreter.spl` | `compiler_interp` | `c-interp` | Calls `spy_checked_dispatch_v1` hooks in `execute_function`, `Copy`/`Move`, `BinOp`/`CheckedBinOp`, `_execute_bounds_check`, `Load`/`Store`/`GetElementPtr`/`GetField`/`SetField`, `_execute_simd_gather`, and `__spy_pool_*` intrinsics | Preserves `ExecIrFastPath` on unselected functions; zero sync file I/O. |
| `src/app/compile/spy_mir_interp_runner_v1.spl` | App binary | `app-compile` | Parses `.spl`, validates `@sanitize`/`@no_sanitize`/`@sklee` via `sanitize_attrs_v1`, lowers AST->HIR->MIR, applies `driver_xray_policy`, calls `MirInterpreter.set_spy_plan_v1` | Imports `c-frontend`, `c-hir`, `c-mir`, `c-driver`, `c-interp`, `std-rt-base`; **zero** `std.common.trace.*` imports (preserves `app-compile` DAG). |
| `src/compiler/70.backend/backend/spy_hir_interp_hook_v1.spl` + `interpreter*.spl` | `compiler_codegen` | `c-backend` | `SpyHirInterpSessionV1` on `EvalContext` & `InterpreterBackendImpl` for `hir_interpreter` checked binop, bounds, and pool checks | Zero overhead when `ctx.spy_session.is_none()`; zero sync file I/O. |
| `src/app/spy/{main,session_cli_v1}.spl` | App binary | `app-test` | `simple spy run` + stateful `enable`/`status`/`findings`/`disable`/`sklee replay`/`demo-joint` | Calls `app-compile` + `std-diagnostics` + `std-io-fs`; never imports `c-interp` or `app-dap` directly. |
| `src/app/cli_debug/debug_broker_adapter_v1.spl` | App binary | `app-dap` | Production wiring of `spy_broker_endpoint_v1` (`debug_service_spy_enable_v1`, `debug_service_spy_disable_v1`) | File IPC via `<root>/<qid>/spy/`. |
| `src/compiler/10.frontend/core/decorator_check.spl` | `compiler_front` | `c-frontend` | Registers `@sanitize`, `@no_sanitize`, `@sklee` in `parser_is_known_decorator` | Matches `sanitize_attrs_v1.spl`. |
| `src/compiler/70.backend/backend/native/mod.spl` | `compiler_codegen` | `c-backend` | Production entry `compile_native_x86_64_checked_pilot_v1` delegating to `checked_native_pilot_v1` | Unprepared `compile_native_x86_64` untouched. |
| `src/compiler/99.loader/hot_swap_pin.spl` | `compiler_driver` | `c-loader` | Re-exports `spy_variant_switch_v1` symbols beside `HotSwapSlot` | Zero new deps (`c-loader` owns both). |
| `src/lib/nogc_async_mut/sanitizer/{lsan/mod,tsan_fasttrack_v1,mod}.spl` + 3 facades | `simple_nogc_async_mut` + 3 packs | `diagnostics` | Exposes `lsan_reachability_v1` through all 4 sanitizer packs; fixes native array aliasing in `tsan_fasttrack_v1` | Pure inward forwarding (`nogc_sync_mut`/`gc_*` -> `nogc_async_mut`). |

---

## 3. Execution Waves

| Wave | Scope | Exit Gate |
|---|---|---|
| **SPY-INT-W0** | Worktree, host binary staging, Carbon plan/arch/design/task docs | Plan & docs committed cleanly on `work/spy-interp-carbon-20261215`. |
| **SPY-INT-W1** | `MirInterpreter` & `SpyInterpPlanSnapshotV1` pre-effect checking | `spy_interp_and_loader_switch_spec.spl` + unit checks green. |
| **SPY-INT-W2** | `spy_mir_interp_runner_v1`, `SpyHirInterpSessionV1`, `simple spy run` | Real `.spl` programs checked via both MIR & HIR interpreters + CLI bundles. |
| **SPY-INT-W3** | Wire 5 Todo-1206 modules + fix Todo-1208 TSan native array aliasing | Zero dead spec-only modules; TSan release snapshot non-aliasing verified. |
| **SPY-INT-W4** | SPipe specs, manuals (`0 stubs`), `doc/07_guide/tooling/spy.md`, selfhost & native runs | All 32+ specs & native probes PASS; Todo 1207 probed honestly. |
| **SPY-INT-W5** | `carbon_lib_packs.sdn` bumps, `.csm` seals, Tracking v2 (§10), audits, PR merge | All gates PASS; PR merged onto `release/1.0.0`. |
