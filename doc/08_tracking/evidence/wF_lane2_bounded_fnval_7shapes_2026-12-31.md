# Release 1.0.0 Wave F Lane 2 — P1 `native_bounded_generic_function_value_crash_2026-12-31` Remaining 7 Shapes Fix & Native LLVM Verification (`2026-12-31`)

## 1. Execution Provenance

- **Wave / Lane:** Wave F Lane 2
- **Target Bug:** `native_bounded_generic_function_value_crash_2026-12-31` (`doc/08_tracking/bug/db/native_bounded_generic_function_value_crash_2026-12-31.sdn`)
- **Status Transition:** `open -> verification_pending` (all 7 remaining shapes verified GREEN natively via `native_program_output` / `native_modules_output`; awaiting Stage-2 LLVM verification for final `fixed` closure)
- **Worktree:** `/home/yoon/dev/wt-rel100-wA-coord`
- **Branch:** `work/rel100-wF-lane2-bounded-fnval-7shapes`
- **Base Commit (`origin/release/1.0.0`):** `62dfbb0925`
- **Host / Environment ID:** `linux_x86_64`
- **Runner Binary:** `/home/yoon/dev/simple/bin/simple` (driving live worktree `MirLowering` -> `MirToLlvm` -> `clang` AOT native executables)
  - **SHA-256:** `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`
- **Carbon Pack Impact:** `version_bump_required: 0` (reused existing `MirLowering` methods without expanding the public interface; `config/build/carbon_lib_packs.sdn` untouched).

---

## 2. RED -> GREEN Verification of All 7 Remaining Shapes

Pre-fix run of `test/01_unit/compiler/50.mir/bounded_generic_fn_value_7shapes_repro_spec.spl` confirmed **0/7 PASS, 7/7 FAIL** (every shape crashed natively with `exit -1` / SIGSEGV). Post-fix run confirmed **7/7 PASS**:

| # | Shape | Pre-Fix (RED) | Post-Fix (GREEN) | Expected Output |
|---|---|---|---|---|
| 1 | Dict value: `var d: Dict<text, fn(Sq) -> f64> = {"a": k}; d["b"] = k` -> `d["a"](Sq(side: 3.5))` | `FAIL (exit -1)` | **`PASS`** | `12.25 6.25` |
| 2 | Tuple member: `val t: (fn(Sq) -> f64, i64) = (k, 1)` -> `t.0(Sq(side: 3.5))` | `FAIL (exit -1)` | **`PASS`** | `12.25 1` |
| 3 | Push into a list: `var xs: [fn(Sq) -> f64] = []; xs.push(k)` -> `xs[0](Sq(side: 3.5))` | `FAIL (exit -1)` | **`PASS`** | `12.25` |
| 4 | Optional parameter: `fn run(f: (fn(Sq) -> f64)?) -> f64` with `run(Some(k))`, `run(k)`, `run(None)` | `FAIL (exit -1)` | **`PASS`** | `12.25 12.25 -1.0` |
| 5 | Generic `f: fn(T)`: `fn apply<T>(f: fn(T) -> f64, x: T) -> f64` with `apply(k, Sq(side: 3.5))` | `FAIL (exit -1)` | **`PASS`** | `12.25` |
| 6 | Array HOFs: `[Sq(side: 2.0), Sq(side: 3.0)].map(k)` and `.filter(is_big)` | `FAIL (exit -1)` | **`PASS`** | `4.0 9.0 1` |
| 7 | Lambda returning a trait: `val mk: fn(f64) -> Area = \p: Sq(side: p)` -> `mk(3.5).area()` and passed to `fn(f64) -> Area` | `FAIL (exit -1)` | **`PASS`** | `12.25 6.25` |

---

## 3. Root Causes & Cohesive MIR Fix (`13` files in `src/compiler/50.mir/`)

All 7 fixes reuse the existing `callable_slot_needs_native_trait_adapt_v1`, `adapt_erased_typeparam_callable_arg_v1`, `lower_expr_for_slot`, and `coerce_native_trait_object` machinery:

1. **Shape 1 — Dict values (`{"a": k}`, `d["b"] = k`, `d.set("b", k)`, empty-dict read):**
   - `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`: forwarded `slot_holds_function_v1(dict_value)` as `DictLit`'s slot type in `int_slot_value_v1`, and extended `lower_assigned_function_field_v1` to handle `HirExprKind.Index(container, _)` for `Dict` and `Array`/`Slice` slots.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: routed `lower_dict_lit` values with `slot_holds_function_v1(sv)` through `lower_expr_for_slot`.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: routed dict `.set(k, v)` values with `slot_holds_function_v1(slot)` through `lower_expr_for_slot`.
   - `src/compiler/50.mir/_MirLoweringExpr/expr_runtime_decode_v1.spl`: recognized `MirTypeKind.FuncPtr(_)` as a concrete non-`i64` MIR type in `resolve_dict_read_mir_type_v1` so reading a function value out of an initially empty `Dict<text, fn(...)>` never decodes the function pointer via `>> 3`.
2. **Shape 2 — Tuple members (`(k, 1)`, `(k, "ok")`, nested tuples):**
   - `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`: returned `true` from `tuple_needs_slot_types_v1` when any element satisfies `slot_holds_function_v1(de)`.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: routed `lower_tuple_lit` elements satisfying `slot_holds_function_v1(slot_type)` through `lower_expr_for_slot`.
3. **Shape 3 — List `push` / `insert` / index-assign (`xs.push(k)`, `xs.insert(1, k)`, `xs[0] = k`, `h.fns.push(k)`):**
   - `src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`: routed `lower_stored_element_v1` through `lower_expr_for_slot` when the array element satisfies `slot_holds_function_v1(element)`.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_array_ops_v1.spl`: routed `lower_unresolved_array_push` and `lower_unresolved_array_insert_v1` (with `receiver_declared_type` fallback for struct-field lists) through `lower_expr_for_slot`.
4. **Shape 4 — Optional parameters (`run(Some(k))`, `run(k)`, `obj.run(k)`):**
   - `src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl`: returned `true` from `enum_payload_needs_contextual_inner_v1` for `HirTypeKind.Function` and lowered `HirTypeKind.Function` via `lower_expr_for_slot` in `lower_declared_enum_payload_expression` so `Some(k)` inside an expected `(fn(Sq) -> f64)?` slot synthesizes the adapter.
   - `src/compiler/50.mir/_MirLoweringExpr/calls_direct_invoke_v1.spl`: bypassed the raw `named_function_operand` and `Lambda` shortcuts when the target parameter is `Optional(Function(...))` so bare `run(k)` and `run(\s: ...)` go through `lower_expr_for_slot` + `ensure_option_handle`.
   - `src/compiler/50.mir/_MirLoweringStmts/call_args_v1.spl`: wrapped `Optional(Function(...))` method arguments via `ensure_option_handle` in `lower_method_call_arg`.
5. **Shape 5 — Generic `f: fn(T)` (`apply(k, Sq(side: 3.5))`, reversed arg order, explicit type args):**
   - `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl`: added struct/class constructor call typing fallback in `erased_callback_hir_bindings_for_call_v1` so `T -> Sq` resolves even when `Sq(...)` follows `k` in the argument list.
   - `src/compiler/50.mir/_MirLoweringExpr/calls_direct_invoke_v1.spl`: merged explicit `call_type_args` into `raw_tp_bindings` before calling `tuple_callback_bindings_v1`.
   - `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl`: extended `tuple_callback_bindings_v1` and `adapt_erased_typeparam_callable_arg_v1` to trigger native-trait adapter synthesis when an erased `TypeParam` parameter is bound to a concrete type requiring `callable_slot_needs_native_trait_adapt_v1(bound_hir, bounded_actual_params[pi])`.
6. **Shape 6 — Array HOFs (`map(k)`, `filter(is_big)`, `count`, `any`, `all`, trailing defaults, `fn(Area)` variables):**
   - `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl`: normalized free-function `HirTypeKind.Function` parameter types through `native_bounded_param_types` on ALL return paths of `resolve_callable_arg_actual_hir_type_v1` (fixing the bug where HIR-stamped `fn(T) -> f64` masked the trait-bounded `{data, vtable}` ABI as an unbounded `TypeParam`).
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_resolution_v1.spl`: adapted/coerced trait-bounded & trait-param callables (and trailing-default callables) in `.map`, `.filter`, `.any`, and `.all`.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_array_hofs_v1.spl`: adapted trait-bounded/trait-param predicates in `lower_array_count_call_v1`.
7. **Shape 7 — Lambda returning a trait (`val mk: fn(f64) -> Area = \p: Sq(side: p)`):**
   - `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl`: coerced declared native-trait parameter and return types in `try_inline_lambda_call` so direct calls to `val`-bound lambdas (`mk(3.5).area()`, capturing lambdas, and trait-param lambdas) box their return into the expected `{data, vtable}` trait object rather than returning a raw `Sq*` pointer to a trait-object dispatch site.

---

## 4. Test & Regression Matrix (Sequential Native Execution)

| Spec File | Role | Passed / Total | Exit | Verdict |
|---|---|---:|---:|---|
| `test/01_unit/compiler/50.mir/bounded_generic_fn_value_7shapes_repro_spec.spl` | 7-shapes reproducer (was `0/7` RED) | `7 / 7` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/bounded_generic_fn_value_7shapes_prevention_spec.spl` | 7-shapes prevention (`Sq`/`Rect`/class/nested/HOFs/capturing/imported) | `4 / 4` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/bounded_generic_fn_value_repro_spec.spl` | Existing reproducer | `2 / 2` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/bounded_generic_fn_value_prevention_spec.spl` | Existing prevention | `1 / 1` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/native_bounded_generic_function_value_repro_spec.spl` | Existing native reproducer | `4 / 4` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/native_bounded_generic_function_value_prevention_spec.spl` | Existing native prevention | `4 / 4` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/generic_array_hof_type_param_native_prevention_spec.spl` | Generic array HOF regression | `3 / 3` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/native_function_value_forms_repro_spec.spl` | Function value forms repro | `2 / 2` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/native_function_value_forms_prevention_spec.spl` | Function value forms prevention | `2 / 2` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/typed_fn_value_untyped_param_spec.spl` | Typed fn value untyped param | `12 / 12` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/typed_fn_slot_defaulted_param_repro_spec.spl` | Defaulted param fn value | `1 / 1` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/generic_trait_bound_receiver_spec.spl` | Bounded receiver ABI | `12 / 12` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/function_value_refusal_fatal_spec.spl` | Function value refusal | `3 / 3` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/array_hof_lambda_record_param_field_spec.spl` | Array HOF lambda record param | `12 / 12` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/lambda_bound_call_direct_spec.spl` | Bound lambda direct call | `6 / 6` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/lambda_final_return_native_spec.spl` | Lambda final return | `5 / 5` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/reassigned_lambda_variable_native_spec.spl` | Reassigned lambda var | `13 / 13` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/untyped_module_lambda_generic_param_native_spec.spl` | Untyped module lambda generic param | `3 / 3` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/any_tuple_lambdas_pairs_spec.spl` | Tuple callback adapter | `2 / 2` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/typed_fn_value_text_slot_native_spec.spl` | Text slot native *(ex 2/2 PASS; ex 1 fails pre-existing on base `62dfbb0925` with `E-FIELD-UNKNOWN-RECEIVER` in `fn p_n(v) -> i64: v.n` from `function_lowering.spl:3566`, unrelated to this lane)* | `1 / 2` *(pre-existing ex 1)* | `1` | Pre-existing on base |

---

## 5. Mandatory 8-Gate Verification

All 8 gates verified PASS against `origin/release/1.0.0..HEAD`:
1. `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: **PASS** (`version_bump_required: 0`)
2. `sh scripts/check/check-bug-db-table-shape.shs`: **PASS**
3. `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`: **PASS**
4. `sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD`: **PASS**
5. `sh scripts/check/check-frozen-migrated-sources.shs --range origin/release/1.0.0..HEAD`: **PASS**
6. `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD`: **PASS**
7. `sh scripts/audit/direct-env-runtime-guard.shs --working`: **PASS**
8. `test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0`: **PASS**
