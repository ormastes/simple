# Wave 1 Lane 2 Evidence: Rust Seed JIT `check`, Spec Hooks, Sandbox `dlsym`, and Index-Store Writers

- Branch: `work/w1-l2-seed-jit-hooks-20270102`
- Base: `origin/release/1.0.0` (`6d8225df8a4be0e0666c761002d15933b15149a6`)
- Environment: `linux-x86_64`
- Rebuilt Release Seed Binary: `src/compiler_rust/target/release/simple`
- Rebuilt Release Seed SHA-256: `f5759b5390cac7bf523b2a1b638534b2963557b3fa79345469507da34bb6bb90`
- Date: `2027-01-02`

## Bugs Closed

1. `seed_jit_check_refuses_every_file_with_a_type_name_2026-12-31` (P2)
2. `seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24` (P2)
3. `seed_jit_import_resolves_shadows_jit_sandbox_2026-12-24` (P3)
4. `seed_index_store_known_by_missing_result_2026-12-23` (P3)

## Root Causes & Fixes

### 1. `seed_jit_check_refuses_every_file_with_a_type_name_2026-12-31`
- **Root Cause**: When co-compiling modules into one flattened HIR unit (`src/app/check/main.spl` or any caller importing `compiler.frontend.parser_types_expr`), `parser_types_expr.spl` declares `extern fn rt_tuple_get<T>(tuple: i64, index: i64) -> T?` and calls it inside `_sffi_tuple_get<T>(tuple: any, index: i64)`, while `std.nogc_sync_mut.rt_prims` (loaded later) declares `extern fn rt_tuple_get(pair: (i64, i64), index: i64) -> i64`. `hir/lower/module_lowering/module_pass.rs` tracked owner-scoped extern return types (`flatten_extern_owner_returns`) but overwrote `HirModule::extern_param_types` last-wins. MIR's `callee_param_types` therefore saw parameter 0 of `rt_tuple_get` as `(i64, i64)` (non-scalar) instead of `i64` (raw scalar) and skipped unboxing the `any`-typed `tuple` argument (which had been int-boxed when entering `_sffi_tuple_get(tuple: any, ...)`). `rt_tuple_get` received a tagged integer instead of a heap tuple pointer, returned `nil`, and `parser_type_kind_named_name` returned `""`, triggering `internal: failed to extract named type`.
- **Fix**: Recorded per-owner extern parameter types in `Lowerer::flatten_extern_owner_params` (`hir/lower/lowerer.rs`, `hir/lower/module_lowering/module_pass.rs`). In `hir/lower/expr/calls.rs`, when co-compiled modules disagree on an extern's parameter types, stamped the calling module's own `HirType::Function { params, ret }` onto `func_hir.ty`, which MIR's `callee_param_types` consults before falling back to the flat `extern_param_types` map.

### 2. `seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24`
- **Fix**: Harvested verified commits from `work/fix-seed-jit-spec-hooks-wave5f98-20261231` (`b5512fcfcf`, `9aef035d26`, `7a85e668ab`): real zero-arg closure lowering for `before_each`/`after_each`, strict compile-time and runtime arity/type fail-closed checks, live `local_map` capture scoping, local-shadow-safe narrow BDD assertion lowering inside lambdas/do-blocks, and RAII snapshot pin retention in `bdd_sffi.rs`. Re-verified on the current base `6d8225df8a` and rebuilt release seed.

### 3. `seed_jit_import_resolves_shadows_jit_sandbox_2026-12-24`
- **Root Cause**: `jit.rs::jit_import_resolves` excluded the 14 refusing twin symbols in `simple_runtime::jit_sandbox_twins`, but `codegen/jit_dlsym.rs` (`dlsym_lookup` / `dlsym_resolves`) did not, leaving `codegen/cranelift_sffi.rs` (`admit_jit_import`, `jit_import_resolvable`, `builder.symbol_lookup_fn`) and `jit.rs`'s `symbol_lookup_fn` able to resolve the refusing twins via `dlsym` in `--export-dynamic` seeds.
- **Fix**: Moved `is_interpreter_only_jit_sandbox_extern` into `codegen/jit_dlsym.rs`, guarded both Unix and Windows `dlsym_lookup` (and thus `dlsym_resolves`) to return `None`/`false` for all 14 symbols (`rt_jit_sandbox_*`, `rt_jit_compile_ir`, `rt_jit_ir_function_count`, `rt_jit_call_desc`, `rt_jit_entry_count`), and re-exported the predicate from `codegen/jit.rs`.

### 4. `seed_index_store_known_by_missing_result_2026-12-23`
- **Fix**: Added MIR + end-to-end Cranelift JIT tests in `src/compiler_rust/compiler/tests/array_bounds_jit.rs` (`all_array_writers_unread_set_goes_on_and_index_assign_stops`) plus `.spl` reproducer and prevention specs pinning every array writer (`i64`, `u8`, `bool`, `text`, `u32`, `u64`, `f64`, and generic `[any]`): unread `a.set(9, v)` retains `dest: Some(_)` and continues cleanly with the array intact, while `a[9] = v` emits `dest: None` and traps with `array index out of bounds: index is 9 but length is 3`.

## Verification Results

### Rust Unit and Integration Tests
- `cargo test -j 2 --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- flattened_extern_ flattened_conflicting_rt_tuple_get_param_types_extract_named_type_on_jit jit_sandbox_twins hybrid_host_jit_callbacks_resolve_and_jit_import_resolves_never_shadows_sandbox`: 6/6 PASS
- `cargo test -j 2 --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test array_bounds_jit`: 5/5 PASS
- `cargo test -j 2 --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib bdd_sffi`: 13/13 PASS
- `cargo test -j 2 --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_spec_entry_counts`: 13/13 PASS

### Live Verification on Rebuilt Release Seed (`f5759b5390cac7bf523b2a1b638534b2963557b3fa79345469507da34bb6bb90`)
- Direct `src/app/check/main.spl` on valid `fn main() -> i64: 0`:
  - `SIMPLE_EXECUTION_MODE=jit`: `Semantic check passed with complete syntax and semantic coverage (1 file(s))`, exit 0.
  - `SIMPLE_EXECUTION_MODE=interpreter`: `Semantic check passed with complete syntax and semantic coverage (1 file(s))`, exit 0.
- `test/fixtures/repro/boot_seed/jit_spec_entry_before_each_failure_passes.spl`:
  - Strict JIT, non-strict JIT, and interpreter: `executed=1 passed=0 failed=1`, exit 1.
- Reproducer & prevention specs (all PASS on both `SIMPLE_EXECUTION_MODE=interpret` and strict `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1`):
  - `test/01_unit/bugs/seed_jit_check_type_name_repro_spec.spl`: 1/1 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_jit_check_type_name_prevention_spec.spl`: 2/2 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_repro_spec.spl`: 1/1 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_prevention_spec.spl`: 10/10 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_jit_sandbox_dlsym_shadow_repro_spec.spl`: 1/1 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_jit_sandbox_dlsym_shadow_prevention_spec.spl`: 1/1 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_index_store_unread_set_repro_spec.spl`: 1/1 PASS (interp & strict JIT)
  - `test/01_unit/bugs/seed_index_store_unread_set_prevention_spec.spl`: 1/1 PASS (interp & strict JIT)
