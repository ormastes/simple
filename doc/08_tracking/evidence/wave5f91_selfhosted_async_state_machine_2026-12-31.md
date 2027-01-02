# Wave 5F-91 Evidence: Self-Hosted Async State Machine Completion

- **Bug ID:** `selfhosted_async_state_machine_incomplete_2026-12-24`
- **Branch / Base:** `release/1.0.0` (`origin/release/1.0.0` at `d37da61b2e`)
- **Platform:** `linux-x86_64`
- **Date:** `2026-12-31`
- **Status:** `verification_pending` (awaiting fresh post-fix Stage-2 compiler rebuild; signed Stage-2 binary on host is from older `bf4a6ea820`)
- **Seed Binary Digest (sha256):** `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`

## Root Cause Summary

Four defects prevented self-hosted lowering and execution of `async fn` bodies containing one or more `await` expressions:

1. **Unqualified state enum variant names and wrong AST call shapes (`poll_generator.spl`, `desugar_async.spl`):**
   - `make_state_constructor` emitted bare `Call(Ident("State1"), ...)` instead of qualified `MethodCall(Ident("<fn>State"), "State1", ...)` (or `Field(Ident("<fn>State"), "State0")` for unit `State0`), and `PatternKind.Enum` left the enum owner empty (`""`), producing `unresolved name State1` in both the self-hosted HIR interpreter and native LLVM builds.
   - `make_generator_call`, `make_ready`, and `make_poll_call` emitted `Call(Field(...))` instead of `MethodCall`, and `make_poll_call` passed a waker argument to 0-argument `Future.poll()`.
   - `poll_function_to_ast` left parameter and return types as `TypeKind.Infer`, preventing HIR enum owner resolution on `match state:`.
2. **Missing `Future.from_generator` in `src/lib/` (`future.spl`, `poll.spl`):**
   - `src/lib/nogc_async_mut/async/future.spl` defined `Future.from_value` and `Future.pending`, but had no `Future.from_generator`.
   - Added a lazy self-initializing generator cell table keyed by a 24-byte magic-tagged epoch token (`"SGENFUT\x01" + id + epoch`) in the existing `state: [u8]` field, preserving `Future<T>`'s 2-field layout (100% compatible with seed-synthesized futures, direct `Future(state: [], poll_result: ...)` literals, and MIR's `is_class_erased_container_owner_v1` raw-word ABI) while preventing aliasing with non-generator futures, immediately clearing `cell.step` upon completion, and recycling slots via an O(1) free-list on `drop()`.
   - Updated `Future.map`, `Future.then`, and `Future.timeout` to handle generator futures across both pending-then-ready and already-completed transitions.
3. **Missing parameters, live locals, mutable `var` locals, and sub-expression awaits (`suspension_analysis.spl`, `state_enum.spl`, `poll_generator.spl`):**
   - `analyze_suspensions` ignored `func.params`, checked liveness only inside the `await` expression itself rather than in subsequent statements, and did not hoist sub-expression awaits (e.g., `(await f()) + 1`).
   - `State0` had no parameter fields, `State1..N` used `TypeKind.Infer`, and `poll_generator` bound every resolved await to hardcoded `value` rather than the statement's `val`/`var`/assignment target.
4. **Dropped statements between sequential awaits (`poll_generator.spl`, `desugar_async.spl`):**
   - `generate_ready_arm` skipped all statements between await `k` and await `k + 1`, and `append_final_segment` previously evaluated the final post-await expression twice.
   - Added a generated `__{fn}StateBox` progress driver inside `Future.from_generator` that advances through consecutive ready transitions within a single `poll()` and suspends without re-executing earlier segments when an awaited future returns `Poll.Pending`.

## Adversarial Review Hardening (All 12 Findings Resolved)

- **P0-1 (Short-circuit `and`/`or`/`??`):** `AwaitHoister` no longer hoists `await` out of the RHS of `BinOp.And`, `BinOp.Or`, or `ExprKind.NullCoalesce`; RHS `await`s stay gated behind short-circuit evaluation and are lowered via `lower_residual_awaits_expr`.
- **P0-2 / P1-1 (Control-flow `await` consistency & bounded inline polling):** `find_await_stmt_indices` now checks strictly `stmt_direct_await(stmt) != None` (1-to-1 with `analyze_suspensions_normalized`), `AwaitHoister` hoists unconditional `If.cond`/`IfChain.arms[0].cond`/`MatchCase.scrutinee`/`For.iter`, and any remaining branch/loop/short-circuit `ExprKind.Await` is lowered by `lower_residual_awaits_block` with a bounded poll loop (`__cf_polls < 1024`) plus `drop()` before returning or panicking on permanently pending futures so zero raw `ExprKind.Await` escapes and no infinite busy-spin can occur.
- **P1-1 / P1-2 / P2-2 (Generator slot leak, recycling, & runtime drop):** `_FutureGenCell.step` is replaced with `_future_gen_noop` immediately upon `Poll.Ready` and `complete()`, awaited sub-futures are auto-dropped upon `Poll.Ready` in `poll_generator.spl`, `Future.map`/`then`/`timeout` call `src.drop()` immediately on `Poll.Ready(value)` and track `drop_src_state`/`drop_then_cell` to release in-flight `src`/`next_fut` slots if dropped early, `Runtime.run_once()` calls `drop()` on completed task futures before removing them, and `Future.drop()` releases cells back to `_future_gen_free_ids` (verified `<= 4` cells after 120 nested futures and `<= 6` cells after 40 `map().then()` chains).
- **P1-2 (`Future.map`/`then`/`timeout`):** Generator futures now propagate through `Future.from_generator` + `_FutureThenCell` in `map`/`then`/`timeout` instead of returning a permanently dead `Future.pending<U>()`.
- **P1-3 (Generic `async fn` & generic helpers):** `StateEnum`, `StateBox`, and `poll_<fn>` preserve `func.type_params` whenever variant fields are resolved, `build_async_type_env` isolates generic declarations for argument-unified substitution (never leaking unbound type parameters), `infer_expr_ast_type` handles `ExprKind.StructLit` and falls through `Some(TypeKind.Infer)` annotations, and `type_is_concrete_ast` rejects both `"any"` and `"Any"`.
- **P1-4 (Left-to-right evaluation order):** `hoist_eval_before_await` hoists preceding impure/non-trivial operands before sub-expression `await`s across calls, method calls, binary ops, indexing, literals, and assignment targets.
- **P1-5 / P2-1 (Variable/parameter shadowing & field/index/method mutations):** `infer_async_state_types` snapshots `var_types` per suspension point, `is_var_live_across` stops at shadowing `val`/`var` declarations, and `arm_mutates_incoming_var_list` detects direct, field (`s.f = v`), index (`a[i] = v`), and method-receiver (`s.inc()`, `a.push(v)`) mutations strictly before any shadowing declaration.
- **P1-6 (Nested early returns):** `rewrite_early_returns_stmt` recurses into `Val`/`Var`/`Assign`, and `rewrite_early_returns_expr` routes `ExprKind.Return` through `make_typed_early_return_expr`.
- **P2-1 (Magic-tagged `Future.state`):** 24-byte `"SGENFUT\x01" + id + epoch` token prevents aliasing with arbitrary non-generator `state: [u8]` buffers and ABA on recycled slots.
- **P2-2 (Immediate state release on completion):** `__{fn}StateBox.state` uses `<StateEnum>?`, set to `None` immediately upon `Poll.Ready` (normal and early returns) so live vars and awaited sub-futures drop immediately without adding a `Done` arm to `poll_<fn>` (keeping `poll_statement_order_spec.spl` and exhaustive match coverage intact).
- **P2-3 (Lazy module enum/class copy):** `desugar_module` keeps `generated_enums` and `classes_with_actors` lazy until an async function or actor is encountered.
- **P2-4 (Additional coverage):** Added adversarial tests covering `Future<any>` fallback, `Poll` helpers, and `Future.map`/`then`/`timeout`.

## Files Changed

- `src/lib/nogc_async_mut/async/future.spl`
- `src/lib/nogc_async_mut/async/poll.spl`
- `src/lib/nogc_async_mut/async/runtime.spl`
- `src/compiler/10.frontend/desugar/suspension_analysis.spl`
- `src/compiler/10.frontend/desugar/state_enum.spl`
- `src/compiler/10.frontend/desugar/poll_generator.spl`
- `src/compiler/10.frontend/desugar/desugar_async.spl`
- `test/01_unit/compiler/async/selfhosted_async_state_machine_repro_spec.spl`
- `test/01_unit/compiler/async/selfhosted_async_state_machine_prevention_spec.spl`
- `test/01_unit/compiler/async/selfhosted_async_state_machine_adversarial_spec.spl`
- `config/build/carbon_lib_packs.sdn` (bumped `simple_nogc_async_mut` 1.198.0 -> 1.199.0 and `compiler_front` 1.92.0 -> 1.93.0)
- `doc/08_tracking/bug/db/selfhosted_async_state_machine_incomplete_2026-12-24.sdn`

## Verification Results (`linux-x86_64`)

All native LLVM executions ran with `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` under `systemd-run --user --scope -p MemoryMax=5G`:

- `test/01_unit/compiler/async/selfhosted_async_state_machine_repro_spec.spl`: **3/3 PASS**
  - Exact 2-await repro (`before, in one 4, between, in one 5, after, result 45`) passed in live self-hosted HIR interpreter (`InterpreterBackendImpl`) and live hardened native LLVM binary.
  - Multi-step `Poll.Pending -> Poll.Ready -> cached Ready` re-polling (`before|start 4|pend 4|p1:P|ready 4|between|start 5|pend 5|p2:P|ready 5|after|p3:45|p4:45`) passed in live HIR interpreter and live hardened native LLVM binary with zero duplicate side effects.
  - `std.async.future.Future.from_generator` verified directly on seed interpreter with `Pending -> Ready -> cached Ready` and `is_ready()`.
- `test/01_unit/compiler/async/selfhosted_async_state_machine_prevention_spec.spl`: **3/3 PASS**
  - Parameters, `val` locals, and mutated `var` locals across 3 sequential awaits (`142`) passed in live HIR interpreter and live hardened native LLVM binary.
  - Nested `async fn`, unit/void `async fn`, sub-expression await hoisting, assignment await, early returns before/between awaits, and user params named `value`/`future` passed identically in live HIR interpreter and live hardened native LLVM binary.
  - AST statement placement confirmed middle statements between two awaits land in the middle resume arm.
- `test/01_unit/compiler/async/selfhosted_async_state_machine_adversarial_spec.spl`: **4/4 PASS**
  - Short-circuit `and`/`or`/`??`, control-flow `await` before top-level `await`, branch-only `await`, `if await cond():`, and zero escaped `ExprKind.Await` verified in AST, live HIR interpreter, and live hardened native LLVM binary.
  - Left-to-right eval order, type-changing variable shadowing, parameter shadowing, and early returns nested inside `val`/`var`/`assign` verified in live HIR interpreter and live hardened native LLVM binary.
  - Generic `async fn`, generic helper calls, `Future<any>` fallback, O(1) slot recycling (`<= 4` cells across 120 generator futures), and 24-byte magic-tag non-aliasing verified in AST, live HIR interpreter, and live hardened native LLVM binary.
  - `Future.map`, `Future.then`, `Future.timeout`, `drop()`, and `Poll` helpers verified on generator futures.
- Existing specs (all PASS — 21/21 files):
  - `test/01_unit/compiler/async/poll_statement_order_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/async/desugar_async_tuple_return_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/frontend/no_await_future_lowering_spec.spl`: **6/6 PASS**
  - `test/01_unit/compiler/50.mir/generic_future_scalar_payload_spec.spl`: **2/2 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_fn_ready_future_spec.spl`: **2/2 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_promise_pair_spec.spl`: **4/4 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_promise_pair_persistence_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_runtime_completed_bounded_spec.spl`: **4/4 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_core_reexport_spec.spl`: **2/2 PASS**
  - `test/01_unit/lib/nogc_async_mut/async_task_state_spec.spl`: **1/1 PASS**
  - All 12 remaining compiler async/desugar specs (`async_desugar_integration_spec`, `async_frame_analysis_spec`, `async_mir_interpreter_spec`, `async_mir_spec`, `async_pipeline_spec`, `async_reservation_analysis_spec`, `async_spawn_analysis_spec`, `async_state_machine_spec`, `poll_generator_spec`, `state_enum_spec`, `suspension_analysis_spec`, `desugaring_spec`): **PASS** (12/12).

## Remaining Stage-2 Gate

- `status` remains `verification_pending` until a fresh Stage-2 compiler binary is rebuilt from post-fix `release/1.0.0` sources and runs the multi-await repro in `simple run` and `simple native-build --backend llvm`.

## Wave 1 Lane 3 Harvest & Review Follow-Up (2027-01-02)

- **Base SHA:** `d85c5b8fe8e8d3ddbf35ef41de50a3d0044a5583` (`origin/release/1.0.0`)
- **Code SHA:** `11fb074f861ae743c7d08dc03fcdd7a586804b9b`
- **Seed SHA-256 (`linux-x86_64`):** `f5759b5390cac7bf523b2a1b638534b2963557b3fa79345469507da34bb6bb90`
- **Additional Fixes:**
  - Exported `expr_root_ident` from `src/compiler/10.frontend/desugar/suspension_analysis.spl` and used it in `src/compiler/10.frontend/desugar/poll_generator.spl` so direct field/index await assignment targets (`c.total = await ...`, `nums[0] = await ...`) stay mutable in resume arms; added `direct_field_index_await_assign` assertion in `test/01_unit/compiler/async/selfhosted_async_state_machine_adversarial_spec.spl`.
  - Annotated `drop_done_stmts: [Stmt]` and `full_ready_body: [Stmt]` in `src/compiler/10.frontend/desugar/poll_generator.spl` to keep `frontend_collision_and_cli_any_rules_spec.spl` free of `W-ANY-USE-002` warnings.
  - Bumped `config/build/carbon_lib_packs.sdn` (`simple_nogc_async_mut` `1.201.0 -> 1.202.0`, `compiler_front` `1.93.0 -> 1.94.0`).
