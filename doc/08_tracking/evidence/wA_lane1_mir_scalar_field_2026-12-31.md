# Wave A Lane 1 Evidence — MIR Scalar & Field Literal Types (2026-12-31)

- **Branch:** `work/rel100-wA-lane1` (base `origin/release/1.0.0` = `43c52af37f5794e2ede04f0afb04ea31cf5a1e7c`)
- **Host:** `linux-x86_64`
- **Seed binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Carbon pack bump:** `compiler_mir` `2.273.0` (`abi 2.273`) -> `2.274.0` (`abi 2.274`) in `config/build/carbon_lib_packs.sdn`

---

## Bug 1 (P1): `native_float_into_declared_integer_keeps_fraction_2026_12_31`

### Root Cause
1. In `src/compiler/50.mir/mir_lowering_stmts.spl`, the `Let` coercion guard emitted `MirInstKind.Cast` for explicitly annotated narrow integers (`I8`..`U32`) and floats (`F32`/`F64`), but skipped `I64`/`U64` bindings initialized from `F32`/`F64`. Consequently, `effective_type` fell into `else if self.local_is_float(init_local)` and overrode the declared `i64`/`u64` type with `f64`, leaving `val direct: i64 = f` and `val scaled: i64 = f * 255.0` as un-truncated doubles (`35.87`, `9146.85`).
2. Struct/class constructor initializers (`switch_try_construct_v1.spl`), field assignments (`assignments_v1.spl`), local variable reassignments (`assignments_v1.spl`), explicit and implicit function returns (`expr_index_return_match_v1.spl`, `function_lowering.spl`), call arguments (`calls_direct_invoke_v1.spl`, `call_args_v1.spl`), and module slots (`typed_slots_v1.spl`) did not emit `MirInstKind.Cast` when a float value entered a declared integer slot. For struct/class fields, LLVM `store_field_bits` bitcast `double` bits into the `i64` slot word instead of numerically truncating.

### Fix Summary
- Copy `module.local_annotation_provenance` onto `MirLowering` (`src/compiler/50.mir/mir_lowering_types.spl`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`) so MIR lowering distinguishes written `: i64` / `: u64` annotations from HIR-inferred/synthesized binding types (`local_has_explicit_annotation_v1`).
- Add `float_to_int_slot_local_v1(value, declared)` in `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl` to emit `MirInstKind.Cast` (`@llvm.fptosi.sat.*` / `@llvm.fptoui.sat.*`, truncating toward zero) when a raw `F32`/`F64` local flows into an explicitly declared `HirTypeKind.Int` slot (skipping `exists_scalar_word_locals` and non-integer/generic slots).
- Wire float-to-integer conversion at `Let`/`Var` bindings (`mir_lowering_stmts.spl`), local & compound & field assignments (`assignments_v1.spl`), struct/class constructor fields (`switch_try_construct_v1.spl`), explicit & implicit returns (`expr_index_return_match_v1.spl`, `function_lowering.spl`), direct & method call arguments (`calls_direct_invoke_v1.spl`, `call_args_v1.spl`), and module slots (`typed_slots_v1.spl`).
- Unannotated float locals (`val y = pos * 2.0`, `val arith = 3 * 4.5`), declared `f64`/`f32` bindings, generic erased slots, and strict HIR interpreter `interp_check_scalar_place_v1` guards remain intact.

### RED -> GREEN Verification
- **RED (pre-fix):** `test/01_unit/compiler/mir/native_float_into_declared_integer_repro_spec.spl` failed (2/3 passed, 1/3 failed):
  - Native stdout: `direct 35.87 later 35 scaled 9146.849999999999 cast 35 cast scaled 9146` (expected `direct 35 later 35 scaled 9146 cast 35 cast scaled 9146`)
  - Negative/zero stdout: `-35.87 -0.9 0.9 0.0 -0.0 -73.24` (expected `-35 0 0 0 0 -73`)
- **GREEN (post-fix):**
  - `test/01_unit/compiler/mir/native_float_into_declared_integer_repro_spec.spl`: **3/3 PASS** (LLVM IR `@llvm.fptosi.sat.i64.f64`, native execution exact match, HIR interpreter parity & strict guard verified)
  - `test/01_unit/compiler/mir/native_float_into_declared_integer_prevention_spec.spl`: **2/2 PASS** (`val`/`var`, `i64`/`i32`/`u64`, `f32`/`f64`, reassignments, struct/class constructors & field stores, tail & explicit returns, call args, negative truncation, unaffected float locals)

---

## Bug 2 (P2): `native_float_array_literal_in_constructor_is_boxed_2026_12_31`

### Root Cause
1. `lower_array_lit` (`src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`) checked `ctx_mir.kind` for `MirTypeKind.U8` and `MirTypeKind.U64` to construct packed arrays from `element_context`/`slot_element`, but omitted `MirTypeKind.F64`. Thus `Holder(m: [])` and `Holder(m: [1.5, 2.5])` (via `lower_struct_array_initializer_v1 -> lower_declared_enum_payload_expression -> lower_array_lit`) fell through to boxed `rt_array_new`.
2. `lower_assigned_u64_array_lit_v1` (`src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`) only dispatched to `lower_packed_u64_array_lit_v1` for field/local assignments, omitting `[f64]` and `[u8]` so `self.m = []` and `outer.inner.m = []` also emitted boxed `rt_array_new`.

### Fix Summary
- Add `case MirTypeKind.F64:` to `lower_array_lit` (`method_calls_collection_literals_v1.spl`) dispatching to `lower_packed_f64_array_lit_v1` (and allow empty `[u8]` via `slot_element` to use `lower_packed_u8_array_lit_v1`).
- Extend `lower_assigned_u64_array_lit_v1` (`typed_slots_v1.spl`) to also dispatch `[f64]` (through `hir_float_collection_literal` + `lower_packed_f64_array_lit_v1`) and `[u8]` (`lower_packed_u8_array_lit_v1`) on field and local assignment targets.
- Keep `src/lib/nogc_async_mut/engine/physics/data/float_array.spl` workaround intact until Stage-2 binary verification completes, avoiding any performance regression in un-rebuilt binaries.

### RED -> GREEN Verification
- **RED (pre-fix):** `test/01_unit/compiler/mir/native_float_array_literal_in_field_repro_spec.spl` failed (1/2 passed, 1/2 failed):
  - `make_ctor` emitted `%l1 = call ptr @rt_array_new(i64 0)` instead of `@rt_array_new_with_cap_f64(`
  - `Holder.reset` emitted `%l1 = call ptr @rt_array_new(i64 0)` instead of `@rt_array_new_with_cap_f64(`
- **GREEN (post-fix):**
  - `test/01_unit/compiler/mir/native_float_array_literal_in_field_repro_spec.spl`: **2/2 PASS** (`make_ctor` and `Holder.reset` emit `@rt_array_new_with_cap_f64` with zero `@rt_array_new`, `fill_and_update` uses `@rt_typed_f64_push` and `@simple.dense.f64_set`, native stdout `ctor:1.5 2.5 3.5|reset:4.25 5.25 6.25`)
  - `test/01_unit/compiler/mir/native_float_array_literal_in_field_prevention_spec.spl`: **2/2 PASS** (named & positional struct/class constructors, default `[f64] = []` field, nested `outer.inner.m = []`, `[f64]`/`[u8]`/`[u64]`/`[i64]` fields, non-empty `[1.5, 2.5]`)

---

## Regression Verification
- `test/01_unit/compiler/mir/float_to_int_saturation_lowering_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/backend/llvm_float_unsigned_cast_spec.spl`: **12/12 PASS**
- `test/01_unit/compiler/20.hir/float_literal_declared_int_tuple_repro_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/backend/interp_list_element_typed_place_repro_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/50.mir/erased_generic_class_optional_field_roundtrip_spec.spl`: **8/8 PASS**
- `test/01_unit/compiler/mir/native_declared_array_length_spec.spl`: **2/2 PASS**

## Stage-2 Follow-up
- Both bugs are advanced `open -> verification_pending` and await rebuilt Stage-2 binary verification before moving to `closed`.
- Post-Stage-2: `src/lib/nogc_async_mut/engine/physics/data/float_array.spl` workaround can be removed once Stage-2 confirms packed f64 fields in physics engine builds.
