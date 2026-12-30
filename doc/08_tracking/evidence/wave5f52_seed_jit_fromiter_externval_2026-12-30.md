# Wave 5F-52 Rust-Seed JIT Verification Evidence (2026-12-30)

- **Host environment:** `linux-x86_64`
- **Base commit (`origin/release/1.0.0` at worktree creation):** `fc8ae59296f71ca4e9da9f738957309099e3fc8b`
- **Rebuilt `simple` seed binary sha256:** `8cdab83f6e54434e984cb99ec9da4b5203fdbdc494c5e9525c4d3226919da4dd`
- **`jit_extern_native_link_tests` binary sha256:** `20371ad333016483372d46c12153e835721f4535bd646748649ce44bdb614576`
- **`simple-compiler` lib test binary sha256:** `1f1ddb9df19672616d6547f896d948c332acbe645b9307ffa423334bd7193716`
- **`jit_returned_closure_any` binary sha256:** `2e1dd76dcda895ac66563a580f787a5364860bf94e7ef83ac56f1a0a11380e56`
- **Cargo resource cap:** every Cargo invocation ran strictly sequentially under `systemd-run --user --scope -p MemoryMax=10G -- env CARGO_BUILD_JOBS=2 CARGO_TARGET_DIR=...`

## 1. `jit_generic_trait_static_array_from_iter_unresolved_2026-12-31` (P2, `open` -> `closed`)

- **Root cause:** `MirLowerer::lower_module` in `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` unconditionally lowered unspecialized generic HIR functions (such as trait default `IterLike.collect<C: FromIterLike<Self.Item>>(self) -> C: return C.from_iter(self)`) and emitted them into `module.vtable_impls`. When `lower_type_param_static_call_expr` ran on the unspecialized body with no bound target for `C`, it emitted `MirInst::Call { target: "array.from_iter" }` (`array_dot_from_iter` in Cranelift JIT). Because the unspecialized template was placed in `vtable_impls`, `reachable_function_names` rooted it even when `main` never called `collect` or only called monomorphized `$__spec_*` instances, dropping the whole module under Cranelift JIT (`SIMPLE_JIT_STRICT: unresolved external symbol 'array_dot_from_iter'`).
- **Fix (`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`):**
  - Added `hir_func_has_unresolved_type_param_static_call` and `MirLowerer::unspecialized_template_fns` to identify generic functions whose bodies contain a non-`default` `HirExprKind::TypeParamStaticCall` for one of their own `generic_params` whose unspecialized fallback callee is not in `available_functions`.
  - Kept those functions in `hir_functions_by_name`, `available_functions`, and `function_param_types` so monomorphized `$__spec_*` call sites still specialize cleanly (including unbounded inferred-target calls via `specialize_named_call`), while omitting their unspecialized bodies from `module.functions` and leaving their vtable slots empty (`None`, preserving canonical vtable slot indices).
- **Verification (`linux-x86_64`):**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_extern_native_link_tests`: `exit 0`, **18 passed, 0 failed, 0 ignored** (includes `seed5f_generic_collect_and_default_jit_matches_interpreter` and `wave5f52_unused_generic_trait_default_from_iter_runs_strict_jit` under `SIMPLE_JIT_STRICT_ALL=1` with 0 `[engine-demotion]`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- mir::lower::tests::seed_regression_tests`: `exit 0`, **32 passed, 0 failed, 0 ignored** (includes `iterator_collect_specializes_const_generic_and_vec_field_in_mir` and `unused_generic_trait_default_from_iter_omits_unresolved_array_from_iter_in_mir`).
  - `test/01_unit/compiler/jit/jit_generic_trait_static_from_iter_repro_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK` on rebuilt seed).
  - `test/01_unit/compiler/jit/jit_generic_trait_static_from_iter_prevention_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK` on rebuilt seed).

## 2. `jit_extern_function_value_typed_as_return_type_2026-12-31` (P3, `open` -> `closed`)

- **Root cause:** `Node::Extern` registration in `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`, `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`, and `src/compiler_rust/compiler/src/hir/lower/import_loader.rs` inserted `e.name -> ret_ty` into `self.globals` without registering `HirType::Function { params, ret }` in `self.declared_function_value_types` or `self.imported_function_value_types`. When `val f = some_extern` lowered the identifier, `named_callable_value_type` returned `None` and fell back to `self.globals`, typing `f` as its return type (`bool` / `i64`) instead of a function type. Calling `f(x)` then failed MIR lowering with `value is not callable` before `exec_core.rs` could emit `reason=hybrid-interp-splice` or reach `JitBackend::first_named_fn_value_load`.
- **Fix (`src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`, `stmt_lowering.rs`, `import_loader.rs`):**
  - Registered `HirType::Function { params, ret }` (using `signature_param_type` for parameters, matching `Node::Function`) in `declared_function_value_types` for module-level and statement-level `Node::Extern` declarations and in `imported_function_value_types` for imported `Node::Extern` declarations.
  - Preserved existing bare-extern JIT safety contracts (`jit_returned_closure_any::bare_extern_pointer_is_still_refused`, `extern_alias_run_tests::strict_jit_still_rejects_a_raw_extern_function_value`, and `mangle_symbol_tests::bodyless_extern_alias_value_loads_its_typed_forwarder`), while ensuring raw `val f = some_extern; f(x)` lowers cleanly through HIR/MIR (emitting `GlobalLoad` with `HirType::Function` and `IndirectCall`, and printing the `hybrid-interp-splice` receipt for unregistered externs) and runtime-aliased `extern("runtime", "rt_file_exists")` values execute natively under `SIMPLE_JIT_STRICT_ALL=1`.
- **Verification (`linux-x86_64`):**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_extern_native_link_tests`: `exit 0`, **18 passed, 0 failed, 0 ignored** (includes `w3_indirect_extern_reference_is_still_detected` passing both `w3_fn_value` and `w3_fn_arg`, plus `wave5f52_extern_fn_value_preserves_function_type_and_alias_runs_strict_jit`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test jit_returned_closure_any`: `exit 0`, **4 passed, 0 failed, 0 ignored** (verifies `bare_extern_pointer_is_still_refused`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- mir::lower::tests::seed_regression_tests`: `exit 0`, **32 passed, 0 failed, 0 ignored** (includes `extern_fn_bound_to_local_has_function_type_and_lowers_indirect_call`).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- mir::lower::tests::seed_regression_tests pipeline::native_project::mangle_symbol_tests hir::lower::tests::same_named_trait_default_tests`: `exit 0`, **42 passed, 0 failed, 0 ignored**.
  - `test/01_unit/compiler/jit/jit_extern_fn_value_function_type_repro_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK` on rebuilt seed).
  - `test/01_unit/compiler/jit/jit_extern_fn_value_function_type_prevention_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK` on rebuilt seed).
