# Wave E Lane 1 Evidence: Native Function-Value Forms & Importer Void Method Propagation

- **Lane / Branch:** `rel100-wE-lane1` (`work/rel100-wE-lane1-fnval-void-importer`)
- **Base commit:** `1a285b799e` (`origin/release/1.0.0`)
- **Host / Seed:** `linux_x86_64`, Rust seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` lowering this tree's pure-Simple `src/compiler/` to LLVM IR and executing native ELF binaries via `native_program_output` / `native_modules_output`
- **Status transition:** `open -> verification_pending` for both bugs (awaiting rebuilt Stage-2 LLVM verification before final closure)

## Bugs Addressed

### 1. `native_function_value_forms_refused_2026-12-31` (P2)
- **Root Causes (all 6 forms):**
  1. `val f = k` where `k` is imported and declared without `->`: `ModuleSurfaceCallable` published no inferred return for non-tuple untyped functions, leaving `k`'s imported symbol with `type_ == None`, and MIR's function-value path did not recover the provider's lowered signature.
  2. `val f = if c: twice else: k`: lowering a top-level function as a value (`expr_dispatch.spl`, `expr_field_provenance_v1.spl`) did not record its `HirTypeKind.Function` via `remember_local_hir_type`, so `remember_merged_arm_identity` saw untyped arms; `mir_stmts_hir_types_agree` also lacked a `Function` arm for cross-module nominal parameter/return aliases.
  3. `var hook = k` at module level (untyped): `lowered_const_value_type` (`trait_impl_lowering.spl`) handled `SymbolKind.Const` but not `SymbolKind.Function`, leaving `hook` typed `Infer`; `_surface_infer_const_type` (`module_surface_declarations.spl`) and `register_provider_global_bindings_with_initializer_policy_v1` (`provider_globals.spl`) did not carry `Function` types across module boundaries.
  4. `fn run(f = k)` (untyped default function param): `lower_param` delegates to `lowered_const_value_type`, and `_surface_default_type_v1` only checked constants, not functions, so `f` stayed `Any` and hit `dynamic callable requires proven arity before indirect emission`.
  5. `val f = Calc.twice` (static method as a value): `ExprKind.Field` in HIR (`expression_core.spl`) skipped type declarations (`Class`/`Struct`/`Enum`), emitting `HirExprKind.Field(NamedVar(Calc), "twice")` which failed MIR as `undefined variable Calc`.
  6. `extern fn rt_math_sqrt(x: f64) -> f64; val f = rt_math_sqrt` (same-module & imported): `expr_dispatch.spl` emitted `MirInstKind.Const` (which carries no `MirCallOrigin`) and `try_lower_function_value` omitted `call_origin`, so `MirToLlvm` defaulted to `MirCallOrigin.Source` and renamed `rt_math_sqrt` to `__simple_local_rt_math_sqrt`, failing at link time.
- **Fixes:**
  - `src/compiler/20.hir/hir_lowering/module_surface_types.spl`, `module_surface_declarations.spl`, `_Items/module_callable_types.spl`, `_Items/module_reexport_materialization.spl`: added scalar `inferred_unit_return_v1` and `inferred_simple_return_name_v1` to `ModuleSurfaceCallable`, plus `_surface_function_value_type_v1` for untyped module bindings and parameter defaults.
  - `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl`: handle non-generic `SymbolKind.Function` in `lowered_const_value_type`.
  - `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`: resolve non-generic static methods (`SymbolKind.Function`) on type declarations in `ExprKind.Field` to `_hir_callable_named_var_payload`.
  - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `expr_field_provenance_v1.spl`, `method_calls_resolution_v1.spl`: emit function values via `emit_cast(MirOperand(..., call_origin: provider_callable_call_origin_v1))` (preserving `MirCallOrigin.Foreign` for externs while keeping local `rt_*` Simple functions on `MirCallOrigin.Source`) and record their proven `HirTypeKind.Function` via `function_value_hir_type_v1` + `remember_local_hir_type`.
  - `src/compiler/50.mir/_MirLowering/module_lowering.spl`, `provider_globals.spl`: populate `self.fn_return_types` for imported untyped-return callables from `providers` (`register_imported_untyped_callable_returns_v1`) and propagate imported `HirTypeKind.Function` globals onto consumer symbols.
  - `src/compiler/50.mir/mir_lowering_stmts.spl`: add `HirTypeKind.Function` arm to `mir_stmts_hir_types_agree`.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_function_value_forms_repro_spec.spl`: **2/2 PASS** (single-module forms 2-6 -> `7.0 10.5 10.5 10.5 3.0 3.0`; multi-module forms 1, 5, 6 -> `void 2.5` / `10.5 3.0 4.0`).
  - `test/01_unit/compiler/mir/native_function_value_forms_prevention_spec.spl`: **2/2 PASS** (reassigned module `var`, `val` static hook, `elif` join, HOF static/extern args, local Simple `rt_*` fn isolation, imported helper-inferred fn, void fn, default fn param, imported `var` hook, static method, and extern fn).

### 2. `native_importer_takes_value_of_function_without_result_2026-12-31` (P3)
- **Root Cause:** An imported method without `->` whose body provably returns nothing (`me plain(x: i64): self.n = x`) had `method_type == None` at the importer, so callers assumed `i64` (`0`) instead of `Unit` (`()`), and void method calls emitted a placeholder `Const(0, i64)` without `HirTypeKind.Unit` provenance. Additionally, `W-UNIT-VALUE-USED` did not track binary/unary operands, `==`/`!=`, `if`/`elif`/`while` conditions, string interpolations, or assignments.
- **Fixes:**
  - `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`: added `_surface_callable_is_provably_unit_v1`, strictly separating provably void bodies (empty, assignment, binding, loop, bare `return`, `()`, `if` without `else`, sole docstring, unshadowed builtin `print`/`println`/`eprint`) from unknown-result bodies (undeclared value-returning calls/expressions remain unknown).
  - `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl`, `_Items/module_reexport_materialization.spl`: propagate `inferred_unit_return_v1` as `HirTypeKind.Unit` on imported callables and foreign method returns.
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_resolution_v1.spl`: stamp `HirTypeKind.Unit` via `remember_local_hir_type` on void method call placeholders (`InstanceMethod` & `TraitMethod`).
  - `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl`, `expr_string_interp_v1.spl`, `_MirLoweringStmts/control_flow_loops_v1.spl`, `mir_lowering_stmts.spl`: check `find_local_hir_type == Unit` in `unit_value_settle_v1`, and track `W-UNIT-VALUE-USED` for binary/unary operands (skipping `== ()`), `if`/`elif`/`while` conditions (`lower_cond_expr`), string interpolations (`lower_string_interpolation`), and non-discard/non-Unit assignments (`unit_value_expect_assign_v1`).
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/hir/native_importer_void_method_repro_spec.spl`: **2/2 PASS** (emits `W-UNIT-VALUE-USED` for `` `k` `` / `` `plain` ``; native output `() 4`).
  - `test/01_unit/compiler/hir/native_importer_void_method_prevention_spec.spl`: **3/3 PASS** (warns on operand, `==`, `if` condition, string interpolation, and assignment; zero warnings on discarded calls and undeclared value-returning methods; native output `() () 5 7 60`).

## Verification Results

### New Reproducer & Prevention Specs (4/4 PASS, 9/9 examples)
- `test/01_unit/compiler/mir/native_function_value_forms_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/native_function_value_forms_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_importer_void_method_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_importer_void_method_prevention_spec.spl`: **3/3 PASS**

### Existing HIR & MIR Regression Specs (Zero Regressions Introduced)
- `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl`: **21/21 PASS**
- `test/01_unit/compiler/50.mir/unit_function_value_use_imported_spec.spl`: **13/13 PASS**
- `test/01_unit/compiler/50.mir/importer_untyped_value_spec.spl`: **5/5 PASS**
- `test/01_unit/compiler/mir/w10d_module_fn_value_direct_call_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/20.hir/undeclared_tuple_return_type_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/mir/native_imported_undeclared_tuple_return_any_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/typed_fn_value_text_slot_native_spec.spl`: 1/2 (`passes any results` PASS; `main.spl` `fn p_n(v): v.n` pre-existing `E-FIELD-UNKNOWN-RECEIVER` baseline from `fd78effd7b`, unrelated to this lane).
