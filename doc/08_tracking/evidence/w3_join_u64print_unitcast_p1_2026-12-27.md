# Wave-3 MIR/Codegen P1 Audit & Fix Receipt (`W3-JOIN-U64PRINT-UNITCAST-P1`)

- Date: 2026-12-27
- Lane: `W3-JOIN-U64PRINT-UNITCAST-P1`
- Branch: `work/rel100-w3-join-u64print-p1-20261227` (base `origin/release/1.0.0` @ `df63518d1a0138c62c66fd48e66135cfcb0f5ad4`)
- Platform: `linux_x86_64`
- Test runner: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db` (driving this worktree's pure-Simple frontend/HIR/MIR/LLVM lowering and linking this worktree's `src/runtime/runtime_native.c` with `clang`)
- Bug-DB policy: single-writer rule honored (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched)

---

## Summary Table

| Bug ID | Audit Result | Code Landed in This PR | Passing Existing `_spec.spl` Paths (`>= 2`) | Recommended Disposition |
|---|---|---|---|---|
| `native_join_on_non_text_elements_prints_only_separators_2026-12-24` | Step a (runtime panic) done; Step b (`W-JOIN-NON-TEXT`) was missing literal receivers (`[...].join(sep)`); Step c (`E-JOIN-NON-TEXT`) awaits full-closure P3/P4 lowering scan | Extended `W-JOIN-NON-TEXT` to literal receivers in `method_calls_literals.spl` + unit tests + tree scan | `test/01_unit/compiler/50.mir/mir_verify/join_non_text_advisory_spec.spl` (8/8), `test/01_unit/compiler/mir/join_text_elements_native_spec.spl` (7/7) | **`STAYS BLOCKED`** (Step a + Step b now 100% complete; blocker narrowed solely to Step c `E-JOIN-NON-TEXT` promotion after full-tree P3/P4 scan) |
| `native_declared_list_of_u64_prints_address_2026-12-24` | Plain `[1u64, 2u64]` + `push("x")` already fixed; `rt_array_concat` packed `u64` + tagged mixed concat & `spl_core_slot_value` / `array_box_slot` signed-box loss were unfixed; `box_runtime_value(U64)` remains blocked by pinned `rt_tagged_add` / `OperatorValue` no-unsigned-dynamic-arithmetic policy across all 3 runtimes | Fixed `spl_core_slot_value` + `rt_array_concat` in C (`runtime_native.c`), `array_box_slot` + `rt_array_concat` in Simple Core (`core_array.spl`, `core_array_ops.spl`), enabled `[any].concat([u64])` in MIR (`method_calls_literals.spl`), added native + C selfcheck coverage | `test/01_unit/compiler/mir/list_join_any_side_native_spec.spl` (1/1), `test/01_unit/compiler/mir/list_declared_native_spec.spl` (11/11) | **`STAYS BLOCKED`** (packed `u64` + tagged `rt_array_concat` fixed across C/Simple Core/MIR; blocker narrowed strictly to `OperatorValue` unsigned dynamic-arithmetic policy + `rt_tagged_add`/`rt_any_*` unsigned support in C, Simple Core & Rust seed + `box_runtime_value` U64 wiring) |
| `native_untyped_param_cast_of_unit_gives_address_2026-12-25` | Typed `unit`/`newtype` casts already work across HIR/core interpreter and native LLVM; untyped-param `fn raw(x) -> i64: x as i64` on `5 as Dist` remains genuinely blocked because Decision 48 units are untagged 1-field heap records (TODO #1221) and `optional_scalar_static_some_spec.spl:80,251` requires untyped `v as i64` to compile as `RUNTIME` | Audit + verification only (no unsafe speculative ABI/policy break) | `test/01_unit/compiler/mir/unit_cast_back_spec.spl` (8/8), `test/01_unit/compiler/mir/unit_cast_underlying_prevention_spec.spl` (3/3) | **`STAYS BLOCKED`** (genuinely blocked on `blk_untagged_unit_runtime`: requires tagged runtime unit records via TODO #1221, untyped-param monomorphization, or explicit policy decision on untyped `as` casts) |

---

## Detailed Findings & Fixes

### 1. `native_join_on_non_text_elements_prints_only_separators_2026-12-24`

- **Audit findings:**
  - Decision 39 defines `join` for `[text]` only in three steps: (a) native runtime panic `"panic: join needs text elements"`, (b) advisory warning `W-JOIN-NON-TEXT` where element type is known + tree count, (c) compile error `E-JOIN-NON-TEXT` once full-closure P3/P4 scan confirms zero hits.
  - Step a was already implemented (`emit_join_operand_check_v1`, `emit_join_array_check_v1`).
  - Step b was previously wired only for runtime-array receivers (`case _:`, `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:6630`) and skipped literal receivers (`case ArrayLit(jn_elements, _):`, lines 6582–6615).
  - Step c cannot be promoted on this lane without violating `mir_verify_levels.spl` (which requires a full-closure P3+P4 zero-hit scan before error promotion) and breaking `join_text_elements_native_spec.spl` (which verifies Step a runtime panics) and `join_non_text_advisory_spec.spl`.
- **Code changes:**
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`:
    - Extracted shared `join_non_text_hir_kind_v1(elem: HirType) -> text`.
    - Added `join_literal_element_non_text_kind_v1(elem_expr, elem_local)` and `warn_join_literal_non_text_v1(receiver, elem_expr, elem_local, already_warned)` and invoked it in `case ArrayLit(jn_elements, _):` so literal receivers emit `W-JOIN-NON-TEXT` at most once on the first known non-text element (`integer`, `float`, `bool`, `char`, `optional`) while staying silent on text, empty literals, and unknown (`list`/`Any`/`TypeParam`/untyped) elements.
  - `test/01_unit/compiler/50.mir/mir_verify/join_non_text_advisory_spec.spl`:
    - Added 2 new test groups covering literal receivers (int, float, bool, char, optional, mixed `["a", n, 5]`) and silence on text, empty, `list`, generic `T`, and untyped parameter literal receivers.
- **Step b literal-receiver tree scan (`src/` and `examples/`):**
  - Single-line non-slice array-literal `.join(` matches in `src/` and `examples/`: 12 total (`0` non-text Simple `.join` calls; all live Simple sites hold `text`/`.to_text()` elements, plus 3 doc comments and 1 JS string fixture in `src/app/js/main.spl:350`).
- **Verification:**
  - `test/01_unit/compiler/50.mir/mir_verify/join_non_text_advisory_spec.spl`: **8 passed, 0 failed**
  - `test/01_unit/compiler/mir/join_text_elements_native_spec.spl`: **7 passed, 0 failed**
- **Recommended disposition:** `STAYS BLOCKED` — Step a + Step b are now complete; update `blk_join_literal_and_step_c` to note literal-receiver `W-JOIN-NON-TEXT` is landed and only Step c (`E-JOIN-NON-TEXT` promotion after full-closure P3/P4 lowering scan) remains.

---

### 2. `native_declared_list_of_u64_prints_address_2026-12-24`

- **Audit findings:**
  - Plain `var g: list = [1u64, 2u64]; g.push("x")` is already fixed (`list_declared_native_spec.spl` 11/11 pass).
  - **Fixed runtime + MIR gap (packed `u64` + tagged `rt_array_concat` and `spl_core_slot_value` / `array_box_slot`):**
    - While Rust `src/compiler_rust/runtime/src/value/collections.rs:9706` already supported concatenating packed `[u64]` with tagged `[any]`, C `src/runtime/runtime_native.c:14686` explicitly returned `NULL` and Simple Core `src/runtime/simple_core/core_array_ops.spl:465` explicitly returned `0`.
    - Furthermore, C `spl_core_slot_value` (`runtime_native.c:8567`) and Simple Core `array_box_slot` (`core_array.spl:993`) boxed packed `u64` words via signed `rt_value_int` / `rt_value_int_wide`, turning values `>= 2^63` negative instead of unsigned `RT_VALUE_HEAP_UINT`.
    - MIR lowering (`method_calls_literals.spl:8752`) had a temporary guard rejecting `[any].concat([u64])` until `rt_array_concat` handled it.
  - **Remaining genuine blocker (`box_runtime_value(U64)` + `OperatorValue` / `rt_tagged_add` / `rt_any_*`):**
    - `box_runtime_value` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:4018`) still routes `MirTypeKind.U64` through signed `rt_value_int_wide`, so `var g: list = [9223372036854775808u64]` prints `-9223372036854775808`.
    - Switching `box_runtime_value(U64)` to `rt_value_u64` without an explicit language/runtime policy change breaks `s + v` over lists of `u64`, because three pinned cross-runtime contract tests explicitly require `rt_tagged_add(rt_value_u64(-1), rt_value_int(1))` to panic with `"panic: rt_tagged_add: operands require signed integer, float or text"` (`src/compiler_rust/runtime/src/value/tagged_add_tests.rs:53-77`, `test/01_unit/runtime/simple_tagged_add_contract_test.c:63`, `test/01_unit/runtime/compiler_tagged_add_contract_test.c:12`) due to `OperatorValue` (`src/compiler/95.interp/interpreter/operators.spl:18`) having no unsigned variant. Likewise, `rt_any_lt/gt/le/ge/sub/mul/div/mod` (`runtime_any_ops.c`, `core_any_ops.spl`, `collections.rs`) and `rt_value_as_int_wide` do not yet handle `RT_VALUE_HEAP_UINT`. Even the Rust seed interpreter prints `-9223372036854775808` for `var g: list = [9223372036854775808u64]`.
- **Code changes:**
  - `src/runtime/runtime_native.c`:
    - `spl_core_slot_value`: use `rt_core_value_u64_compact` for `RT_CORE_ARRAY_FLAG_U64_PACKED`.
    - `rt_array_concat`: allow mixed packed-`u64` + tagged concat by boxing elements via `spl_core_slot_value` (matching Rust `collections.rs`).
  - `src/runtime/simple_core/core_array.spl` & `src/runtime/simple_core/core_array_ops.spl`:
    - `array_box_slot`: box packed-`u64` values outside `[0, INT64_MAX >> 3]` with `rt_value_u64` (matching C `rt_core_value_u64_compact`).
    - `rt_array_concat`: allow mixed packed-`u64` + tagged concat via `_sffi_core_array_ops_array_box_slot`.
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`:
    - Removed temporary `and not right_is_u64` rejection in `[any].concat([u64])`.
  - `test/01_unit/compiler/mir/list_join_any_side_native_spec.spl`:
    - Replaced rejection assertion with native execution check verifying `[any].concat([2u64, 9223372036854775808u64])` prints `"4 h 1 2 9223372036854775808\n"`.
  - `src/runtime/test/rt_f64_array_semantics_selfcheck.c`:
    - Added mixed tagged + packed-`u64` `rt_array_concat` selfchecks in both operand orders for `7`, `2^63` (`9223372036854775808`), and `UINT64_MAX` (`18446744073709551615`).
- **Verification:**
  - `test/01_unit/compiler/mir/list_join_any_side_native_spec.spl`: **1 passed, 0 failed**
  - `test/01_unit/compiler/mir/list_declared_native_spec.spl`: **11 passed, 0 failed**
  - C selfcheck `src/runtime/test/rt_f64_array_semantics_selfcheck.c`: **PASS** (`86 generic ops x 5 value sets` + new packed-`u64`/tagged concat checks)
  - C selfcheck `src/runtime/test/rt_array_join_refusal_selfcheck.c`: **PASS** (`checks=56 refused=8 concat_checked=1`)
  - C contract test `test/01_unit/runtime/compiler_tagged_add_contract_test.c`: **PASS**
- **Recommended disposition:** `STAYS BLOCKED` — packed `u64` + tagged `rt_array_concat` is now done across C, Simple Core, and MIR; narrow `blk_unsigned_tagged_rt_helpers` strictly to `OperatorValue` unsigned dynamic-arithmetic policy + `rt_tagged_add`/`rt_any_*` unsigned support in C, Simple Core, and Rust seed + `box_runtime_value` U64 wiring.

---

### 3. `native_untyped_param_cast_of_unit_gives_address_2026-12-25`

- **Audit findings:**
  - Typed casts of `unit` and `newtype` values (`d as i64`, `5 as Dist`, cross-module units, range-checked units, `u64` units, non-scalar newtypes) work cleanly across HIR interpreter, core interpreter, and native LLVM (`unit_cast_operand_v1` and `lower_cast_to_unit_v1` in `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`).
  - Untyped-parameter cast `fn raw(x) -> i64: x as i64` called with `raw(5 as Dist)` genuinely remains blocked on `blk_untagged_unit_runtime`:
    1. Decision 48 represents `unit`/`newtype` values as untagged 1-field heap records (`unit_record_v1`, `expr_dispatch.spl:10453`) with no runtime heap marker distinguishing them from arbitrary structs or raw words.
    2. Rejecting untyped `v as i64` in `lower_cast_or_convert` would break `test/01_unit/compiler/mir/optional_scalar_static_some_spec.spl:80,251` (which explicitly requires `fn r_cast_untyped(v) -> bool: take(v as i64)` to compile as `RUNTIME`) as well as valid untyped-parameter casts across `src/`.
    3. Silently unboxing unit arguments at untyped call sites would violate Decision 48 identity/equality semantics (`x == Dist(5)` vs `x == 5`) and formatting.
    4. Proper resolution requires either runtime-tagged unit records (coordinated across C runtime, Simple Core, Rust seed, and pure-Simple backends via TODO #1221 / `blk_todo_1221_struct_marker`), untyped-parameter monomorphization, or an explicit language policy change on untyped `as` casts.
- **Verification:**
  - `test/01_unit/compiler/mir/unit_cast_back_spec.spl`: **8 passed, 0 failed**
  - `test/01_unit/compiler/mir/unit_cast_underlying_prevention_spec.spl`: **3 passed, 0 failed**
- **Recommended disposition:** `STAYS BLOCKED` — blocker `blk_untagged_unit_runtime` confirmed valid and unchanged.
