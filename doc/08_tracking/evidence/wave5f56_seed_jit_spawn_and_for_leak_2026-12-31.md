# Wave 5F-56 Evidence: Seed JIT Spawn SIGILL and For-Loop Entry-Snapshot Struct Element Leak

- Date: 2026-12-31
- Platform: `linux-x86_64`
- Code commit SHA: `1cdf2d6a502d7dc5323a213e73d918e100dd0b70`
- Seed binary digest (`src/compiler_rust/target/debug/simple`): `sha256:2969f20aec4eaf440047be078edfaa2c2c44a563b495d727425fccca6b570fc5`

## Bug 1: `seed_jit_spawn_function_call_illegal_instruction_2026-12-31` (P2)

### Root Cause
1. In `src/compiler_rust/compiler/src/mir/lower/lowering_expr_async.rs` (`lower_actor_spawn_expr`), the spawned expression was lowered in the caller's block and `body_block` was left completely empty with `Terminator::Unreachable`. When outlined into an actor entry function, Cranelift lowered `Terminator::Unreachable` to a hardware trap (`ud2` on x86_64 / `udf` on aarch64), so the spawned actor thread terminated the process with `SIGILL` (signal 4, exit code 132).
2. In `src/compiler_rust/compiler/src/codegen/shared.rs` (`create_outlined_function`), `BodyKind::Actor` did not clear `outlined.params` (unlike `BodyKind::Future`), so spawning from a function with parameters produced an outlined actor signature that mismatched `extern "C" fn(*const u8)` called by `rt_actor_spawn`.

### Before-Fix Reproduction (RED)
Running `jit_spawn_val_binding_function_call_does_not_sigill` (`var G = 0; fn gset(x: i64) -> i64: G = x; x; fn main(): val b = spawn gset(1); print "out"`) printed `out` and terminated with:
`signal: 4, SIGILL: illegal instruction` (rc 132).

### Fix
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_async.rs`: lower the actor body inside `body_block` via `lower_outlined_body_expr` with `stmt_temp_regs` isolated and released inside `body_block`, terminate with `Terminator::Return(None)` when still `Unreachable`, then switch back to `original_block` and emit `MirInst::ActorSpawn`.
- `src/compiler_rust/compiler/src/codegen/shared.rs`: clear `outlined.params` for `BodyKind::Actor` so the outlined actor always takes a single `ctx` parameter, and shift `LocalAddr` indices `>= original_param_count` to `1 + (idx - original_param_count)`.

### Post-Fix Verification (GREEN)
- `cargo test -p simple-compiler --test jit_spawn_function_call_repro` (with `MALLOC_PERTURB_=165`): 3/3 PASS.
- `cargo test -p simple-compiler --lib actor_spawn`: 5/5 PASS.
- Direct strict JIT repro (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1 simple <file>`): prints `out`, exit code 0; `launch(3, 4)` with `spawn gset(42)` + `join(h)` prints `49`, exit code 0.
- `test/01_unit/compiler/seed/seed_jit_spawn_function_call_sigill_repro_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (strict JIT).
- `test/01_unit/compiler/seed/seed_jit_spawn_function_call_sigill_prevention_spec.spl`: 3/3 PASS (interpreter), 3/3 PASS (strict JIT).

## Bug 2: `seed_for_loop_entry_snapshot_elements_never_freed_2026-12-31` (P2)

### Root Cause
In `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`, `emit_snapshot_struct_elements` replaced every element of the private `rt_array_copy` entry snapshot with a fresh `copy_if_value_type` deep value-struct copy (`rt_struct_alloc_typed`), but loop exit / `break` / `return` / BDD example `return` only called `rt_array_free(snapshot)` and never freed the copied struct blocks.

### Before-Fix Reproduction (RED)
`mir_frees_snapshot_elements_only_when_non_escaping` failed before the fix with:
`sum_with_hidden_call: non-escaping for-loop snapshot must free copied struct elements (rt_free count = 0)`.

### Fix and Memory-Safety Proof
- `src/compiler_rust/compiler/src/mir/lower/returned_struct_free.rs`: added `for_body_keeps_snapshot_elements_local(body, invariants, l)` requiring:
  1. `mentions_are_scalar_or_text_field_reads(body, l)` (and same for `invariants`), rejecting bare `l`, nested value-struct field reads/replacements (`m.inner = repl`), array/class fields, and method calls on `m`.
  2. No `&` reference (`HirExprKind::Ref`) taking the address of `l` or its fields.
  3. No mention of `l` inside any outlined body (`Lambda`, `GeneratorCreate`, `FutureCreate`, `ActorSpawn`), recursively walking nested `Block`/`UnsafeBlock` statements.
- `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`: extended `for_entry_snapshots` entries to `ForEntrySnapshot { snapshot, lambda_depth, struct_elements_free }`.
- `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`:
  - `emit_snapshot_struct_elements` records one `rt_object_unscoped(copied_elem)` creation token in a synthetic `i64` local on the first copied heap element (O(1) calls per snapshot).
  - `emit_free_snapshot_struct_elements` checks `rt_object_release_ok(token_local) == 1` once (skipping empty snapshots and transient-scope-reclaimed snapshots cleanly) and frees every copied element via `emit_guarded_struct_free_with_inner(elem, element_ty, &inner)` (outer + deep-copied nested value-struct blocks only; never shared `text` or array/class fields).
  - CFG single-free invariant:
    - Normal loop completion (`header -> exit_id`) and `break` (`HirStmt::Break -> Jump(exit_id)`) both converge on `exit_id`, which pops the snapshot entry and calls `emit_for_snapshot_release_one` exactly once before `rt_array_free(snapshot)`.
    - Function `return`, lambda `return`, and BDD example `return` bypass `exit_id` and call `emit_for_snapshot_releases` (filtered by `lambda_depth` and `scope.snapshot_base`) after return-value evaluation and defers, freeing each active enclosing snapshot once before leaving.

### Post-Fix Verification (GREEN)
- `cargo test -p simple-compiler --test for_loop_snapshot_elements_free_jit` (with `MALLOC_PERTURB_=165`): 3/3 PASS.
  - Live RSS check across 2,000,000 outer+inner snapshot copies (4,000,000 struct allocations): `RSS before=54 MB, after=54 MB, growth=0 MB`.
- `cargo test -p simple-compiler --test for_loop_alias_snapshot_parity` (with `MALLOC_PERTURB_=165`): 1/1 PASS.
- `cargo test -p simple-compiler --test for_in_struct_copy_release_jit` (with `MALLOC_PERTURB_=165`): 2/2 PASS.
- `cargo test -p simple-compiler --lib object_release_tests` (with `MALLOC_PERTURB_=165`): 73/73 PASS.
- `test/01_unit/compiler/seed/seed_for_loop_entry_snapshot_elements_free_repro_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (strict JIT with `MALLOC_PERTURB_=165`).
- `test/01_unit/compiler/seed/seed_for_loop_entry_snapshot_elements_free_prevention_spec.spl`: 3/3 PASS (interpreter), 3/3 PASS (strict JIT with `MALLOC_PERTURB_=165`).
