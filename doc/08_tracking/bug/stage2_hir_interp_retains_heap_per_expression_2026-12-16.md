# Stage 2 HIR Interpreter Retains Heap Per Evaluated Expression

- **Date:** 2026-12-16
- **Status:** OPEN (P2)
- **Shard:** `doc/08_tracking/bug/db/stage2_hir_interp_retains_heap_per_expression_2026-12-16.sdn`
- **Owner / Location:** `src/compiler/70.backend/backend/env.spl`

## Summary

Self-hosted Stage 2 `run` (HIR interpreter) retains heap per non-scalar evaluated expression/statement and never frees it in no-GC native mode. Differential measurements remain constant per iteration regardless of array length or class allocations.

## Empirical ARM64 Verification (2026-12-18, `carbon-p2w6`)

Re-confirmed on `linux_aarch64` with Stage-2 `9320c88e` (`9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`):

- `test/fixtures/stage2_interp_retention/scalar_loop_32000.spl`: `414,424 KiB` Max RSS (`2.71s`)
- `test/fixtures/stage2_interp_retention/index_store_32000.spl`: `981,968 KiB` Max RSS (`5.47s`)
- `test/fixtures/stage2_interp_retention/call_32000.spl`: `1,816,544 KiB` Max RSS (`7.80s`)

## Root Cause Analysis & Retention Reductions (2026-12-18)

In native no-GC Stage 2 (`50.mir/` lowering), per-iteration heap retention in non-scalar loops (`index_store_32000.spl`, `call_32000.spl`, vs `scalar_loop_32000.spl` which hits `try_exec_fast_while_loop`) is driven by:
1. **By-value `struct` entry & rebind deep copies (`copy_struct_value_recursive` / `maybe_copy_struct_value`):**
   - `InterpreterBackendImpl` was a `struct`, copying `self` on every `eval_expr` / `exec_stmt` / `exec_assign_stmt` / `assign_compound_place` / `eval_binop_expr` / `eval_block_body_mode` / `call_hir_function` hop.
   - `HirExprKind.Binary` rebound `left`/`right` to typed `HirExpr` locals and passed both `HirExpr`s into `eval_binop_expr` (only needed for `Shr` / mixed int-float unsignedness).
   - `exec_assign_stmt` unconditionally called `resolve_assign_slot_type(target, ctx)` (even for non-literal `NamedVar`/`Var`/`Binary` RHS) and `interp_note_val_struct_replacement(target, Some(value), ...)` (even when `_interp_vs_frames` is empty).
   - `eval_while` hopped through `run_loop_body_in_scope(body, ...)` (copying `HirBlock` twice per iteration) even when `not needs_scope`, and `eval_block_body_mode` rebound every `stmt` to a typed `HirStmt` even on discarded statements.
   - `Call` fast-path allocated `[]` for `arg_values` / `cp_pargs`, allocated `named_names: Dict<text, bool>` in `validate_param_args_contextual_integers`, deep-copied `HirFunction` / `HirBlock` for contextual-int checks even on `i64` functions, and called `copyout_finish` even when no copy-out/transfer was pending.
2. **Environment allocation & `owned_arrays` churn (`src/compiler/70.backend/backend/env.spl`):**
   - `scope_declared_types` allocated a fresh `Dict<text, HirType>` on every typed-param call (`inc(x: i64)`) and discarded it on `pop_scope`/`truncate_scopes`.
   - `resolve_binding_peek` allocated `ResolvedBinding` + `Option<Value>` even for scope-index / existence checks (`reown_pushed_array`, `is_uninit`, `clear_uninit`, `resolve_assign_slot_type`, `copyout_finish`).
   - `assign_compound_place` and `eval_named_array_push` called `store_binding` (which deleted from `owned_arrays`) followed immediately by `mark_owned_array`.
   - Note: `Environment.scopes` (`[Dict<text, Value>]`) retains its `var scope = self.scopes[i]; scope[k] = v; self.scopes[i] = scope` writeback because the Rust seed interpreter treats `Dict` as value-typed inside arrays; `50.mir/` lowers `Dict` by handle (`rt_dict_set` in place, no `rt_dict_copy`), though Stage 1 built by the Rust seed (`stored_array_copy.rs`) emits `rt_dict_copy` on container stores.

### Changes Landed
- `src/compiler/70.backend/backend/env.spl`: added `free_declared_types` Dict pool (capped at `ENV_FREE_SCOPE_POOL_MAX`), `resolve_scope_index_peek`, `has_binding`, and `store_owned_array_binding`.
- `src/compiler/70.backend/backend/interpreter.spl`: converted `InterpreterBackendImpl` from `struct` to `class`; skipped `stmt_t` rebind on discarded/non-tail statements; gated `validate_param_args_contextual_integers` on narrow-int slots before allocating `named_names`.
- `src/compiler/70.backend/backend/interpreter_binop.spl` & `interpreter_expr.spl`: added `eval_binop_values` so `Binary` avoids `HirExpr` rebinds and entry copies on common `Int`/`Float`/`String`/`Bool` ops; reused empty arg arrays and skipped `HirFunction` / `copyout_finish` copies when unneeded.
- `src/compiler/70.backend/backend/interpreter_places.spl`: skipped `resolve_assign_slot_type` on non-literal/non-branching RHS, guarded `interp_note_val_struct_replacement` on `interp_has_vs_frames_v1()`, inlined plain var name match, and used `store_owned_array_binding` / `has_binding`.
- `src/compiler/70.backend/backend/interpreter_calls.spl` & `interpreter_control.spl`: pooled `vs_slots`, gated `validate_contextual_integer_tail` and `active_ret_ty` on narrow-int return types, executed non-scoped `eval_while` body directly via `eval_block_body_mode`, and used `store_owned_array_binding` in `eval_named_array_push`.
- `test/01_unit/compiler/backend/interp_env_in_place_scope_and_retention_spec.spl`: 6/6 regression checks covering scoping, shadowing, mutation, `store_owned_array_binding`, `free_declared_types` pooling, loop index stores, typed calls, closures, and E1003 range checks.

Remains **OPEN** awaiting a Phase 3 Stage-2 `run` binary on host to re-measure Max RSS on `test/fixtures/stage2_interp_retention/{scalar_loop,index_store,call}_32000.spl` (the host `simple` binary is a Phase 1 `simple-bootstrap` compiler-only build with no `run`/`test` subcommands).

## Scope Dict Copies (2026-12-22)

The x86-64 compiler from CI run 50945219814 (published as rc.81, built by the
Rust seed) kept about 15 KB per pass of a loop that misses the scalar fast path.
An allocation trace and its disassembly show `rt_dict_copy` in
`Environment.lookup` and `Environment.assign`, right after the `rt_array_get` of
`val scope: Dict<text, Value> = self.scopes[i]`. The seed copies the Dict read
from the index and nothing frees the copy.

`Environment.scopes` now holds `EnvScope` objects (a class with one `vars`
Dict), so the binding shares the scope and needs no write-back.

Same access patterns, 8-entry Dict, 50,000 operations (each lookup scans one
scope), current seed, JIT, max RSS (39,632 KB with no operations):

| | before | after |
|---|---|---|
| lookup | 68,628 KB | 40,904 KB |
| assign | 68,068 KB | 40,852 KB |

### Measured on a rebuilt Stage 2 (2026-12-23): most of the leak remains

Stage 2 `b34f156d5b6e6c2d` (built by the seed from `ee8bcf1389a`, which has the
`EnvScope` change) against rc.81, max RSS:

| fixture | rc.81 | rebuilt |
|---|---|---|
| `scalar_loop_32000` | 49,448 KB | 89,208 KB |
| `index_store_32000` | 627,512 KB | 605,700 KB |
| `call_32000` | 1,815,780 KB | 1,764,520 KB |

The two binaries are not the same product (rc.81 is the full CLI), so the
`scalar_loop` rise may be start-up cost; not investigated.

`rt_dict_copy` is gone from `lookup` and `assign`, but it was a small share. A
trace that includes `calloc` shows about 230 allocations per `index_store` pass
and 490 per `call` pass, nearly all of about 40 bytes and never freed: Value,
Option and Result boxes and struct copies made in `eval_expr`, `exec_stmt`,
`exec_assign_stmt`, `eval_while`, `eval_block_body_mode` and
`call_hir_function`. The runtime heap registry grows with them (tens of MB).
`set_declared_type` and `_recycle_popped_declared_types` still copy a Dict on
each typed call.

The "15 KB per pass" above is the total per pass, not the share of the Dict
copies.

Still **OPEN**: seed-compiled code does not free these temporaries.
