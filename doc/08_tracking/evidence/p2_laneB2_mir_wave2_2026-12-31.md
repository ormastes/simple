# Plan-2 Lane B2 Evidence Report: Pure-Simple MIR Wave 2 (P1 Option-Field Struct Copy + P2 Native `not None` & `"{not n}"` Bool Coercion)

- **Date:** 2026-12-31
- **Branch:** `work/rel100-p2-laneB2-mir-wave2` (based on `origin/release/1.0.0`)
- **Host:** `linux_x86_64`
- **Interpreter Test Binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`, `SIMPLE_LIB=src`)
- **Carbon Pack Bump:** `compiler_mir` `2.267.0 -> 2.268.0` (ABI `2.267 -> 2.268`) in `config/build/carbon_lib_packs.sdn`

## Summary of Assigned Items

| Bug ID | Previous | New Status | Summary |
|---|---|---|---|
| `native_struct_assignment_shares_value_2026-12-30` | `open` (P1) | `open` (Open 3 fixed in source; Open 2 JIT/baremetal/wasm + Stage-2 rebuild proof remain open) | Fixed Open 3: value structs stored into `Option<Struct>` fields (`h.s = e`, `h.s = Some(e)`, `Opt(s: g)`, `Opt(s: Some(g))`, `Option<Struct>` place stores, and enclosing struct copies) now copy before Option wrapping while classes stay shared and `None`/`nil` stay absent. |
| `truth_of_empty_and_absent_values_differs_per_lane_2026-12-31` | `open` (P2) | `open` (unambiguous native defects fixed in source; empty-container/empty-text rule awaits language owner + Stage-2 rebuild proof pending) | Fixed `not None` / `if None` / `Option.None` / `any`-boxed `None` to evaluate as absent (`false` in conditions, `true` under `not`) and fixed `HirUnaryOp.Not` to emit `MirType.bool()` so `"{not n}"` prints `"true"`/`"false"` instead of `"1"`/`"0"`. |
| `selfhosted_interp_any_into_float_place_2026-12-25` | `verification_pending` (P2) | `verification_pending` (untouched) | Verified `interpreter_any_into_float_place_spec.spl` 12/12 PASS; `interp_float_place` already handles `f64?` optionals and `blk_open` awaits the compiler-wide implicit-any-to-float diagnostic per Fable 2026-12-25. |

## Item Details & Verification Results

### 1. `native_struct_assignment_shares_value_2026-12-30` — Open 3 (`open`)
- **Code Changes:**
  - `src/compiler/50.mir/_MirLoweringStmts/value_copy_resources_v1.spl`: Added `copy_optional_struct_handle_v1` (runtime `rt_is_some` + `rt_unwrap_or_self` + `copy_struct_value_recursive` + `emit_option_handle_with_disc`, cycle-guarded via `copy_chain` and excluding classes/enums/units) and added `HirTypeKind.Optional` arm to `m6_deep_clone_struct_field_value_v1`.
  - `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`: Materialized value-struct and `Option<Struct>` places BEFORE `ensure_option_handle` in `case Field(...) -> HirTypeKind.Optional` and added `Option<Struct>` place cloning in `lower_assign_var -> HirTypeKind.Optional`.
  - `src/compiler/50.mir/_MirLoweringExpr/switch_try_construct_v1.spl`: Snapshotted value-struct and `Option<Struct>` field initializers BEFORE `ensure_option_handle` in `lower_struct_construct` (including generic `T?` bindings via `construct_bindings`).
- **Specs Verified:**
  - `test/01_unit/compiler/mir/native_struct_option_field_copy_repro_spec.spl`: **2/2 PASS** (MIR aggregate counts for `h.s = e`, `h.s = Some(e)`, `Opt(s: g)`, `Opt(s: Some(g))`, fresh literal, `None`, class; native LLVM execution prints `field 4 option field 4 option local 4` / `option field in a literal 4` matching HIR interpreter).
  - `test/01_unit/compiler/mir/native_struct_option_field_copy_prevention_spec.spl`: **1/1 PASS** (nested value structs, `h.s = e`/`Some(e)`/`o`, `Opt(s: g)`/`Some(g)`/`o`, holder struct copy `var h5 = h3`, `None`/`nil` absence, `class` reference sharing, recursive `Node?`, generic `Wrap<T>`, native LLVM + HIR interpreter parity).
  - `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: **7/7 PASS**.
- **Remaining:** Stage-2 rebuild verification for Open 3; Open 2 (JIT, baremetal, wasm) remains honestly open.

### 2. `truth_of_empty_and_absent_values_differs_per_lane_2026-12-31` (`open`)
- **Code Changes:**
  - `src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`: Classified `option_none_locals` and `option_value_locals` as `cond_is_optional = true` in `lower_cond_operand` so `None`, `Option.None`, and un-annotated Option bindings evaluate via `rt_is_some`.
  - `src/compiler/50.mir/mir_lowering_stmts.spl`: Propagated `option_value_locals` on the second `Let` branch alongside `nil_locals`.
  - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`: Made `HirUnaryOp.Not` emit `MirType.bool()` (using `MirBinOp.Eq` against `0`/`0.0` for integer/float operands so LLVM and Cranelift both receive canonical booleans) and registered `HirTypeKind.Bool` on the result local.
  - `src/runtime/runtime_native.c`: Added `if (rt_is_none(value)) return 0;` under `RT_VALUE_TAG_HEAP` in `rt_core_value_truthy` so `Option.None` boxed inside `any` is always false while preserving `rt_value_truthy_selfcheck.c` (17/17 PASS, including `""` -> `1`).
- **Specs Verified:**
  - `test/01_unit/compiler/mir/native_not_absent_and_bool_interp_repro_spec.spl`: **2/2 PASS** (LLVM IR contains `rt_is_some` + `rt_raw_bool_to_string`; native LLVM + HIR interpreter print `if_none=false not_none=true not_nil=true interp_zero=true interp_nonzero=false`).
  - `test/01_unit/compiler/mir/native_not_absent_and_bool_interp_prevention_spec.spl`: **2/2 PASS** (bare `None`, qualified `Option.None`, local Option bindings, `Some(0)`, short-circuit `and`/`or` with `None`/`nil`, `any`-boxed `None`/`nil`, `"{not x}"` and bound `not x` across `i64`/`f64`/`bool`/`None`/`nil`, native LLVM + HIR interpreter parity).
  - `src/runtime/test/rt_value_truthy_selfcheck.c`: **17/17 PASS**.
- **Remaining:** Empty-container (`if []`) and empty-text-in-`any` condition semantics await a language-owner rule; Stage-2 rebuild verification pending.

### 3. `selfhosted_interp_any_into_float_place_2026-12-25` (`verification_pending` — untouched)
- Verified `test/01_unit/compiler/backend/interpreter_any_into_float_place_spec.spl`: **12/12 PASS**.
- Confirmed `interp_float_place` (`src/compiler/70.backend/backend/interpreter_calls.spl:1735`) already handles `f64?` optionals; `blk_open` (`"The compiler reports an implicit any into f64, and an integer stops here as well"`) intentionally awaits a compiler-wide diagnostic per Fable 2026-12-25 (existing spec asserts integer conversion). Left untouched.
