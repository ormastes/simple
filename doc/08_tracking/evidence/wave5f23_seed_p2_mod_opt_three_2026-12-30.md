# Wave 5F-23 Evidence: 2 Open P2 Rust-Seed Optional Fixes

- **Date:** 2026-12-30
- **Environment:** `linux-x86_64`
- **Base SHA (`origin/release/1.0.0`):** `3ba1dbbf6eb09592a3143e20d37aeb5acb9af182`
- **Fix Commit SHA:** `99f7e40c7e1fa41cd66b476d779f99686188a7e5`
- **Rebuilt Rust seed binary:** `/home/yoon/dev/wt-wave5f23-seed-p2-mod-opt-three/src/compiler_rust/target/debug/simple`
- **Rebuilt seed SHA-256:** `3ff20078471952b0957d4399dafe49075f065d19d49e7115358f6fa5c6d8d251`
- **Old seed baseline:** `/home/yoon/dev/simple/bin/local/simple` (SHA-256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)

---

## Bug 1: `seed_module_optional_three_reads_absent_2026-12-25` (P2)

### Root Cause
Module-level optional constants initialized to `3` stored the raw untagged word `3`, which collides with `RuntimeValue::NIL` (`TAG_SPECIAL = 0b011 = 3`), causing `(K ?? 0) + 1` to evaluate to `1` instead of `4` on the Rust seed JIT:
1. On the deployed baseline seed (`ce16b73b...`), `val K: i64? = 3` stored raw `3` and printed `1` in strict JIT vs `4` in interpreter mode.
2. On `origin/release/1.0.0` (`3ba1dbbf6eb09592a3143e20d37aeb5acb9af182`), `const_slot_word` in `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs` tagged `HirType::Pointer` (`T?`) and `TypeId::ANY`, but omitted the generic-enum optional spelling `HirType::Enum { name: "Option", .. }` (`Option<T>`). As a result, `val KO: Option<i64> = 3`, `const CKO: Option<i64> = 3`, `var MKO: Option<i64> = 3`, `val KO_B: Option<bool> = true`, and `val KO_F: Option<f64> = 3` still stored raw untagged words (`3` read as `NIL`, `8` read as `1`, `true` read as `false`), and `u64?` did not guard negative/high-bit values out of 61-bit signed `TAG_INT`.
3. In `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`, `slot_holds_tagged_value` and `box_int_for_optional_float` (and `is_optional_any` in `lowering_expr_call.rs`) also omitted `Option<scalar>` / `Option<any>`, so runtime stores into mutable module globals (`MO = 3`), locals, parameters, and returns of `Option<i64>` also wrote raw untagged words (`3` -> absent, `8` -> `1`).
4. In `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs` and `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs`, `dynamic_init_globals` was neither mangled nor included in `has_runtime_init`, risking read-only section placement on LLVM for dynamically initialized optional `val` globals such as `Option<f64> = 3`.

### Fix
1. `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`: extended `const_slot_word` to match `HirType::Enum { name: "Option", .. }` with scalar or `TypeId::ANY` payloads (matching `T?`), and routed negative/high-bit `u64` constants to dynamic init.
2. `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` and `lowering_expr_call.rs`: extended `slot_holds_tagged_value`, `box_int_for_optional_float`, `unbox_scalar_for_raw_slot`, and `is_optional_any` to handle `Option<scalar>` and `Option<any>` identically to `T?` / `any?`.
3. `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs` and `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs`: mangled `mir.dynamic_init_globals` and marked `dynamic_init_globals` writable in LLVM `declare_globals`.

### Verification (RED -> GREEN)
- **Old seed `ce16b73b...` (RED):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 /home/yoon/dev/simple/bin/local/simple run` on `val K: i64? = 3; print "{(K ?? 0) + 1}"`: printed `1` (expected `4`).
  - `test/01_unit/bugs/seed_module_optional_three_repro_spec.spl`: `3 total, 2 passed, 1 failed` (`EXIT=1`).
- **Pre-fix tip seed (RED on `Option<T>`):**
  - `val KO: Option<i64> = 3` printed `1` (`KO ?? 0 + 1`), `KO_B: Option<bool> = true` printed `false`, `K8: Option<i64> = 8` printed `1`, and runtime `MO = 3` read as absent in strict JIT.
- **Rebuilt seed `3ff20078471952b0957d4399dafe49075f065d19d49e7115358f6fa5c6d8d251` (GREEN):**
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 "$BUILT_SEED" run test/fixtures/compiler/seed_module_optional_three/top_level_repro.spl`: prints `4 4`, `EXIT=0`.
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret "$BUILT_SEED" run test/fixtures/compiler/seed_module_optional_three/top_level_repro.spl`: prints `4 4`, `EXIT=0`.
  - `test/01_unit/bugs/seed_module_optional_three_repro_spec.spl`: `3 total, 3 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/bugs/seed_module_optional_three_prevention_spec.spl`: `5 total, 5 passed, 0 failed` (`EXIT=0`), covering `T?`, `Option<T>`, `val`/`var`/`const`, `i8..u64`, `bool`, `f64`, `char`, `0,1,2,3,8,16,-1,nil,None,Some(3)`, local/param/return, cross-module imports, plain non-optional globals, and strict JIT vs interpreter parity.
  - `test/01_unit/compiler/seed_optional_scalar_slots_spec.spl`: `4 total, 4 passed, 0 failed` (`EXIT=0`).

### Specs
- Reproducer: `test/01_unit/bugs/seed_module_optional_three_repro_spec.spl`
- Prevention: `test/01_unit/bugs/seed_module_optional_three_prevention_spec.spl`

---

## Bug 2: `seed_jit_generic_option_coalesce_refused_2026-12-24` (P2)

### Root Cause
In `test/fixtures/repro/rel100_c21f/seed_jit_generic_option_coalesce_refused.spl`, `fn opt<A>(x: Option<A>, d: A) -> A: x ?? d` compiled and printed `4` in interpreter mode, but failed under Rust seed JIT lowering with `error[E1003] type mismatch: opt is declared to return its generic parameter but returns an optional (T?)`:
- In `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` (`lower_coalesce`), `A?` (`HirType::Pointer { kind: PointerKind::Shared, inner: TypeId::ANY }`) narrowed its coalesced result type to `TypeId::ANY`, whereas `Option<A>` (`HirType::Enum { name: "Option", .. }` with payload `TypeId::ANY`) had no matching arm and retained `Option<A>`, triggering `reject_generic_option_return`.
- In the owner-restoration match right below, `Option<[T]>` and `Option<Dict>` were also missing compared to the `T?` pointer arm.

### Fix
1. `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`: added an `Option<ANY>` arm in `lower_coalesce` that narrows to `TypeId::ANY` when `!self.is_option_type(default_hir.ty) && default_hir.ty != TypeId::NIL && !Self::is_option_constructor_ast(default) && !Self::is_erased_option_expr(&default_hir)`, preserving optionality when the default is optional, `nil`, or an erased Option constructor (`Some(...)`, `Option.Some(...)`, `Option::Some(...)`, `None`, `Option.None`, `Option::None`).
2. Extended the `Option` owner-restoration arm in `lower_coalesce` to unwrap `HirType::Array` and `HirType::Dict` payloads consistently with `T?`.

### Verification (RED -> GREEN)
- **Old seed `ce16b73b...` (RED):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 /home/yoon/dev/simple/bin/local/simple run test/fixtures/repro/rel100_c21f/seed_jit_generic_option_coalesce_refused.spl`: `error[E1003] type mismatch`, `EXIT=1`.
  - `test/01_unit/bugs/seed_jit_generic_option_coalesce_repro_spec.spl`: `2 total, 1 passed, 1 failed` (`EXIT=1`).
- **Rebuilt seed `3ff20078471952b0957d4399dafe49075f065d19d49e7115358f6fa5c6d8d251` (GREEN):**
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 "$BUILT_SEED" run test/fixtures/repro/rel100_c21f/seed_jit_generic_option_coalesce_refused.spl`: prints `4`, `EXIT=0`.
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret "$BUILT_SEED" run test/fixtures/repro/rel100_c21f/seed_jit_generic_option_coalesce_refused.spl`: prints `4`, `EXIT=0`.
  - `test/01_unit/bugs/seed_jit_generic_option_coalesce_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/bugs/seed_jit_generic_option_coalesce_prevention_spec.spl`: `4 total, 4 passed, 0 failed` (`EXIT=0`), covering `i64`, `bool`, `text`, `f64`, struct, array, chained coalescing, `Option<A>` vs `A?` parity, and negative `E1003` enforcement for uncoalesced, optional-default, and Option-constructor defaults (`Some(d)`, `Option.Some(d)`, `Option::None`, `nil`, `None`).

### Specs
- Reproducer: `test/01_unit/bugs/seed_jit_generic_option_coalesce_repro_spec.spl`
- Prevention: `test/01_unit/bugs/seed_jit_generic_option_coalesce_prevention_spec.spl`

---

## Rust Unit Tests & Repository Gates
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- module_optional_and_generic_coalesce_tests coalesce_same_declaration_tests option_bare_equality_tests int_literal_float_slot_tests mir::lower::tests::seed_regression_tests`: `48 passed; 0 failed`.
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `version_bump_required: 0` (PASS).
- `sh scripts/check/check-smf-host-symbol-table.shs`: PASS (1576 names checked).
- `sh scripts/check/check-runtime-no-duplicate-rt-symbols.shs`: PASS (2440 symbols checked, 0 duplicated).
- `sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD`: PASS.
- `sh scripts/check/check-rust-duplicate-reexport.shs --range origin/release/1.0.0..HEAD`: PASS.
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`: PASS.
