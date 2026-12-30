# Wave 5F-27: Rust Seed P2 Closures (KernelLaunch, Native Stub Guard, Accessor Arg Check)

- **Date:** 2026-12-30
- **Environment:** `linux-x86_64`
- **Branch:** `work/fix-seed-p2-kernel-stub-acc-wave5f27-20261229`
- **Branch base (`origin/release/1.0.0`):** `b075b1efd4db5e79dbb48dfbe75466fdc7c7bbdd`
- **Code fix commit:** `f9a48a550f5b0a77c4407c810845ba57d43ecb4a`
- **Baseline seed:** `/home/yoon/dev/simple/bin/local/simple` (rev `15d84798375d50be23a904e96259a18b2387fc53`, sha256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
- **Rebuilt seed (`--release --features llvm`):** `src/compiler_rust/target/release/simple` (sha256 `40f1ce71eda14b9363f3c0fd716225daa52a8c28b1e134d42f27c5f5ea872854`)

## Summary of Closed Bugs

| Bug ID | Root Cause | Fix Files | Reproducer Spec | Prevention Spec |
|---|---|---|---|---|
| `seed_compiled_kernel_launch_does_nothing_2026-12-23` | `Expr::KernelLaunch` fell through to `_ => HirExprKind::Nil` in `Lowerer::lower_expr`; `lower_gpu_function_intrinsic` hijacked host `gpu_*_id/dim` Simple functions; `ast_reachability` pruned `gpu_launch_emulated` when referenced only via `KernelLaunch` | `hir/lower/context.rs`, `hir/lower/module_lowering/function.rs`, `hir/lower/expr/mod.rs`, `hir/lower/expr/calls.rs`, `mir/ast_reachability.rs` | `test/01_unit/lib/gpu/kernel_launch_compiled_repro_spec.spl` | `test/01_unit/lib/gpu/kernel_launch_compiled_prevention_spec.spl` |
| `seed_native_build_stubs_undefined_name_2026-12-24` | `generate_stub_object_with_policy` in `pipeline/native_project/stubs.rs` only failed closed on `simple_symbols` and `trait_method_names`, silently fabricating `asm_ret_nil` (tagged nil 3) for undefined user/missing-export symbols | `pipeline/native_project/stubs.rs`, `pipeline/native_project/tests.rs` | `test/01_unit/compiler/driver/native_build_undefined_name_repro_spec.spl` | `test/01_unit/compiler/driver/native_build_undefined_name_prevention_spec.spl` |
| `seed_jit_accepts_accessor_argument_other_int_type_2026-12-23` | `reject_accessor_argument` in `hir/lower/expr/mod.rs` skipped `param != element`, `coerce_numeric_for_float_slot` wrapped accessors in `Cast` before rejection/optional lifting, and neither HIR parameter lookup nor interpreter `reject_accessor_arg` resolved type aliases | `hir/lower/expr/mod.rs`, `hir/lower/expr/calls.rs`, `hir/lower/expr/numeric_array.rs`, `interpreter_call/core/arg_binding.rs` | `test/01_unit/compiler/hir/accessor_arg_other_int_type_repro_spec.spl` | `test/01_unit/compiler/hir/accessor_arg_other_int_type_prevention_spec.spl` |

## RED to GREEN Verification

### 1. `seed_compiled_kernel_launch_does_nothing_2026-12-23`

- **RED (baseline seed `ce16b73b857f`):**
  - 8-line reproducer (`mark<<<grid: 1, block: 2>>>(out, 7)`): interpreter printed `work tag=7` twice then `after launch`; strict JIT (`SIMPLE_JIT_STRICT=1 --mode=jit`) printed only `after launch` (exit 0).
  - `test/01_unit/lib/gpu/kernel_launch_syntax_interpreter_spec.spl` in strict JIT (`SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 --mode=jit`): 0 passed, 5 failed (every launch returned `nil`).
  - `test/01_unit/lib/gpu/gpu_launch_emulated_3d_spec.spl` in strict JIT: 1 passed, 2 failed (`gpu_global_id_x()` and `gpu_grid_dim_*()` returned hardcoded 0/1 from `rt_gpu_*` instead of host emulation state).
- **GREEN (rebuilt `--features llvm` seed `40f1ce71eda1`):**
  - 8-line reproducer: strict JIT (`SIMPLE_JIT_STRICT=1 --mode=jit`), default (`run`), and interpreter (`--mode=interpreter`) all print `work tag=7` twice followed by `after launch` (exit 0).
  - `test/01_unit/lib/gpu/kernel_launch_syntax_interpreter_spec.spl`: 5/5 PASS in interpreter and 5/5 PASS on `cranelift-jit` strict JIT.
  - `test/01_unit/lib/gpu/gpu_launch_emulated_3d_spec.spl`: 3/3 PASS in interpreter and 3/3 PASS on `cranelift-jit` strict JIT.
  - `test/01_unit/lib/gpu/kernel_launch_compiled_repro_spec.spl`: 2/2 PASS in interpreter and 2/2 PASS on `cranelift-jit` strict JIT.
  - `test/01_unit/lib/gpu/kernel_launch_compiled_prevention_spec.spl`: 4/4 PASS in interpreter and 4/4 PASS on `cranelift-jit` strict JIT (including fail-closed checks on missing `gpu_launch_emulated`, invalid `grid`, `shared: -1`, and `stream: -1`).
  - Rust tests: `kernel_launch_executes_emulated_work_items_in_jit` PASS, `mir::ast_reachability::tests::kernel_launch_retains_imported_gpu_launch_emulated` PASS, `ptx_emits_documented_gpu_aliases_without_undefined_store_regs` PASS.

### 2. `seed_native_build_stubs_undefined_name_2026-12-24`

- **RED (baseline seed `ce16b73b857f`):**
  - `SIMPLE_NATIVE_BUILD_RUST=1 simple native-build` on `test/fixtures/repro/vpclean_l3/missing_export/main.spl` (copied outside `test/`) printed `Generating 1 stub functions for unresolved symbols... Unresolved symbol preview: _sffi_env_get`, exited 0, linked an executable, and running the executable printed `stored=true value=missing` (exit 0).
- **GREEN (rebuilt `--features llvm` seed `40f1ce71eda1`):**
  - `test/01_unit/compiler/driver/native_build_undefined_name_repro_spec.spl`: 2/2 PASS — refuses `missing_export` naming `_sffi_env_get` and refuses the 3-file `missing_answer` fixture (both default and `SIMPLE_BOOTSTRAP=1`) with non-zero exit and no output executable.
  - `test/01_unit/compiler/driver/native_build_undefined_name_prevention_spec.spl`: 2/2 PASS — real cross-module definitions build and print `answer 42` on both `cranelift` and `llvm` backends, while unexported nonexistent calls fail closed naming `nonexistent_helper` on both backends.
  - Rust tests: `pipeline::native_project::stubs::` PASS, `test_generate_stub_object_rejects_undefined_user_symbol_not_in_imports` PASS (verifying default fail-closed, `SIMPLE_BOOTSTRAP=1` fail-closed for non-runtime symbols, and `SIMPLE_ALLOW_INTERNAL_STUBS=1` explicit opt-in).

### 3. `seed_jit_accepts_accessor_argument_other_int_type_2026-12-23`

- **RED (baseline seed `ce16b73b857f`):**
  - `test/fixtures/repro/rel100_c21f/seed_accessor_argument_other_int_type.spl` (`var bytes: [u8] = [5]; take(bytes.pop())` into `fn take(n: i64)`): compiled and printed `6` with exit 0 in strict JIT.
- **GREEN (rebuilt `--features llvm` seed `40f1ce71eda1`):**
  - `test/fixtures/repro/rel100_c21f/seed_accessor_argument_other_int_type.spl`: fails closed with exit 1 and `argument type mismatch at 0: optional 'i64?' value from .pop() into non-optional parameter (declared 'i64')` in BOTH `--mode=interpreter` and `SIMPLE_JIT_STRICT=1 --mode=jit`.
  - `test/01_unit/compiler/hir/accessor_arg_other_int_type_repro_spec.spl`: 2/2 PASS in interpreter and 2/2 PASS on `cranelift-jit` strict JIT.
  - `test/01_unit/compiler/hir/accessor_arg_other_int_type_prevention_spec.spl`: 2/2 PASS in interpreter and 2/2 PASS on `cranelift-jit` strict JIT (plain int/float/type-alias slots rejected in both lanes including `[u8].pop() -> f64`, `[f64].pop() -> f32`, `type AccReal = f64`; optional aliases, `T?`, cross-numeric `f64?` returning `5.0` on present `[u8]` and `9.5` on empty `[u8]`, generic `T`, `.unwrap()`, and `??` accepted with exact outputs).
  - Rust tests: `array_accessor_places_jit` 37/37 PASS (including `accessor_argument_other_int_type_and_type_alias_are_refused` with float/alias/optional-float cases), `seed_group2_fixtures_interp` 5/5 PASS (including `accessor_argument_type_alias_is_resolved_in_interpreter`).
  - Smoke check: `src/app/tracking/main.spl` runs cleanly on the rebuilt seed with zero false positives.
