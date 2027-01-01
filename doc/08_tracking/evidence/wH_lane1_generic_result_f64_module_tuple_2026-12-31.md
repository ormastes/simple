# Wave H Lane 1 — Generic `Result` `f64` Payload Bit-Preservation & Module Tuple Optional-Member Initialization (2026-12-31)

## Environment & Binaries
- **Base Commit:** `d37da61b2e` (`origin/release/1.0.0`)
- **Host:** `linux_x86_64`
- **Interpreter (seed):** `/home/yoon/dev/simple/bin/simple` (SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Backend verified:** Pure-Simple MIR lowering + LLVM IR + host `clang` link (`test.helpers.native_program_run.native_program_output`)

---

## Target 1: `native_generic_result_f64_payload_prints_bits_2026-12-31` (`open -> verification_pending`)

### Root Cause
1. **Unmarked raw IEEE-754 enum payloads:** Pure-Simple MIR enum construction (`lower_enum_construct_named`, `lower_enum_lit`, `lower_result_construct_named`, `emit_option_handle_with_disc`, `builtin_method_extras.spl` Result `map`/`map_err`/`ok_or`, and erased enum/Result/Option rebuilders) bitcast `f64`/`f32` payloads into `i64` raw bits and passed them to `rt_enum_new`, leaving `RT_ENUM_FLAG_RAW_F64_PAYLOAD` unset (unlike the seed's `b55c4bf431` runtime infrastructure).
2. **Untyped match extraction without float-box promotion:** Matching `Ok(v)` / `Err(e)` / `Some(v)` on a generic `T` (parameter `x: T`, `b.items[0]` with `struct Box<T>: items: [T]`, or `T?` via deep pattern `Some(Ok(v))`) extracted the raw `i64` word via `rt_enum_payload` / `rt_unwrap_or_self`.
3. **Unchecked `sitofp` at float sinks:** Passing the untyped `I64` payload to `fn show(v: f64)`, joining it into an `f64` match/return, performing `v + 1.0`, binding `val f: f64 = v`, assigning `f = v`, casting `v as f64`, or interpolating `"{v}"` let LLVM emit `sitofp i64 -> double`, turning `0x4004000000000000` (`2.5`) into `4612811918334230528.0` (and for `Some(2.5)` passed as a flat `RtCoreFloat` box, converting the heap pointer address into a float).

### Fix
- **Raw-float enum construction (`rt_enum_new_raw_f64`):**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_try_construct_v1.spl`: emit `rt_enum_new_raw_f64` when constructing a single-field enum variant whose pre-bitcast MIR type is `F64` or `F32` (`lower_enum_lit`, `lower_enum_construct_named`, `lower_result_construct_named`).
  - `src/compiler/50.mir/_MirLoweringExpr/switch_option_handles_v1.spl`, `builtin_method_extras.spl`, `enum_constructor_payload.spl`, `calls_erased_payload_v1.spl`, `expr_call_return_v1.spl`: emit `rt_enum_new_raw_f64` for raw-float Option/Result/enum rebuild sites.
  - `src/compiler/50.mir/array_move/rc_retain_v1.spl`, `boxed_number_rc_v1.spl`: register `rt_enum_new_raw_f64`, `rt_enum_payload_tagged`, and `rt_unwrap_or_trap_tagged` in RC/ownership tables.
- **Untyped match extraction (`rt_enum_payload_tagged`):**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl` and `switch_enum_match_deep_v1.spl`: for single-field untyped/erased enum payload bindings (`effective_payload_type` absent or `TypeParam`/`Infer`/`Error`/`Any`), extract via `rt_enum_payload_tagged` (and for `Option`, check `rt_enum_id == 1` before `rt_enum_payload_tagged`, leaving non-Option flat values untouched). Raw-f64 boxes (`RT_ENUM_FLAG_RAW_F64_PAYLOAD`) are promoted losslessly to `RtCoreFloat* | 1`; raw `i64`/`bool`/`text`/list/struct payloads pass through unchanged.
- **Safe dual float decode at all float sinks (`decode_erased_word_v1`) & untyped formatting:**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_option_handles_v1.spl`: in `decode_erased_word_v1` (when target is `F64`/`F32` and local is an untyped `I64` not in `static_scalar_locals`), check `(word & 7) == 1` and `rt_value_is_float(word)` (which only queries `rt_core_as_heap_float` when tag == `RT_VALUE_TAG_HEAP`, never false-matching raw integers like `42` whose low 3 bits are `2` or `1`/`9` below 4096): decode via `rt_value_as_float(word)` on hit, and fall back to `emit_cast(word, target)` (`sitofp`) on miss so `Ok(42)` widens cleanly to `42.0`.
  - Wired float sinks through `decode_erased_word_v1`: `calls_direct_invoke_v1.spl` (direct call args), `expr_runtime_decode_v1.spl` (`decode_erased_binop_operands`), `mir_lowering_stmts.spl` (`val f: f64 = v`), `function_lowering.spl` (`-> f64` tail), `expr_index_return_match_v1.spl` (`return v`), `assignments_v1.spl` (`f = v`), `expr_casts_and_units_v1.spl` (`v as f64`), and `switch_option_handles_v1.spl` (`adapt_join_arm_v1`).
  - `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl` and `switch_operators_calls.spl`: in `coerce_concat_operand` (`"{v}"`) and `lower_bootstrap_print_call` (`print v`), render heap-boxed `RtCoreFloat` in an untyped `I64` via `rt_raw_f64_to_string(rt_value_as_float(v))` and raw integers via `rt_raw_i64_to_string(v)`.

---

## Target 2: `native_module_tuple_plain_three_optional_member_nil_2026-12-31` (`open -> verification_pending`)

### Root Cause
- Rows 1–6 (mutable module-level tuple/nested-tuple/list-of-tuple reassignments) were already fixed by Wave G Lane 2 (`#22822`, `d37da61b2e`) which wired `HirTypeKind.Optional(_)` into `tuple_needs_slot_types_v1` and `lower_tuple_lit`.
- Row 7 (`val x: (i64?, i64) = (3, 2)` at module level — plus directly initialized `var x: (i64?, i64) = (3, 2)`, nested `val x: (i64, (i64?, i64)) = (1, (3, 2))`, `val xs: [(i64?, i64)] = [(3, 2)]`, and parameter defaults `fn f(t: (i64?, i64) = (3, 2))`) still failed (`nil 2 true` instead of `3 2 false`) because `lower_outside_body_v1` only routed `hir_type_is_scalar_option_v1(declared)` to `lower_expr_for_slot`, falling through to untyped `self.lower_expr(typed)` for tuples and arrays of tuples.

### Fix
- `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`:
  - In `lower_outside_body_v1`: route `tuple_needs_slot_types_v1(declared)`, `Array`/`Slice` of optional/tuple elements needing slot types, and `Optional` of tuple needing slot types through `self.lower_expr_for_slot(typed, declared)`.
  - In `lower_expr_for_slot`: handle `HirTypeKind.Optional(inner)` with `HirExprKind.TupleLit(_)` when `tuple_needs_slot_types_v1(inner)`.
- `src/compiler/50.mir/_MirLowering/module_lowering.spl`:
  - In `lower_module_initializer_v1`: when a module global's symbol type is unresolved (`None`/`Infer`/`Error`/`Any`) and its lowered initializer carries an inferred tuple or array-of-tuple HIR type needing slot types, record that HIR type onto `self.symbols.symbols[const_.symbol.id]` so subsequent `receiver_declared_type` lookups always retain optional-member slot types.

---

## Pack Version Impact
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`:
  - `PASS — 16 pack(s) verified (rebuild=4 relink_only=0, 0 cycles, versions valid)`
  - `version_bump_required: 0` (reused existing `MirLowering` helpers; zero public API or struct layout changes).

## Test Verification (Sequential, Native LLVM via `native_program_output`)
- `test/01_unit/compiler/50.mir/native_generic_result_f64_payload_repro_spec.spl`: **6/6 PASS** (baseline before fix: 0/6 PASS, 6/6 FAIL)
- `test/01_unit/compiler/50.mir/native_generic_result_f64_payload_prevention_spec.spl`: **5/5 PASS**
- `test/01_unit/compiler/50.mir/native_module_tuple_plain_three_repro_spec.spl`: **7/7 PASS** (baseline before fix: 6/7 PASS, Row 7 FAIL)
- `test/01_unit/compiler/50.mir/native_module_tuple_plain_three_prevention_spec.spl`: **4/4 PASS**
- Regression specs (sequential):
  - `test/01_unit/compiler/mir/native_untyped_err_payload_repro_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/mir/native_untyped_err_payload_prevention_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_repro_spec.spl`: **6/6 PASS**
  - `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_prevention_spec.spl`: **5/5 PASS**
  - `test/01_unit/compiler/50.mir/module_variable_suffix_type_spec.spl`: **5/5 PASS**
- **Total:** **42/42 PASS** (0 failed).

## Status
- Both bugs advanced `open -> verification_pending`; final closure awaits rebuilt Stage-2 pure-Simple compiler LLVM verification.
