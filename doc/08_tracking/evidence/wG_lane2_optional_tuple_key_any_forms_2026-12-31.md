# Wave G Lane 2 — Optional-Member Tuple Dict Keys, `any` Forms, and Tuple Ordering Refusal (2026-12-31)

## Environment & Binaries
- **Base Commit:** `2438e121af` (`origin/release/1.0.0`)
- **Host:** `linux_x86_64`
- **Interpreter (seed):** `/home/yoon/dev/simple/bin/simple` (SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Backend verified:** Pure-Simple MIR lowering + LLVM IR + host `clang` link (`test.helpers.native_program_run.native_program_output`)

---

## Target: `native_optional_tuple_key_and_any_forms_wrong_2026-12-31` (`open -> verification_pending`)

### Root Causes & Fixes (6 Reported Forms)
1. **Form 1 (Sum / computed expression as tuple key member in `Dict<(i64?, text), i64>`):**
   - **Root cause:** `lower_tuple_lit` left unannotated computed tuple literals like `(n + 1, "a")` without a recorded `local_hir_type` (even when `hir_elements_inferred_unsafe` was `false` because `n + 1` is in `static_scalar_locals`), and `lower_dict_key` did not thread tuple key slot types into `lower_expr_for_slot`. `declared_tuple_key_v1` then stamped `Tuple([Optional(Int64), Str])` onto a native tuple holding raw `i64(3)` in slot 0, causing `tuple_dict_key_word_v1` to skip `rt_value_int_wide` boxing and insert raw `3` instead of `24` (`3 << 3`).
   - **Fix:**
     - `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`: include `HirTypeKind.Optional(_)` in `tuple_needs_slot_types_v1`.
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: in `lower_tuple_lit`, wrap `HirTypeKind.Optional(_)` slot elements via `lower_expr_for_slot` + `ensure_option_handle` + `coerce_int_option_to_float_option_v1`, and retain inferred tuple HIR types whenever `not hir_elements_inferred_unsafe`; thread `key_tuple_slot` in `lower_dict_key` and `tuple_needs_slot_types_v1(sv)` in `lower_dict_lit`.
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: thread `tuple_needs_slot_types_v1` for both key and value in `d.set(k, v)`.
     - `src/compiler/50.mir/_MirLoweringExpr/tuple_dict_key_v1.spl`: normalize optional tuple key members in `tuple_dict_key_word_v1` via `scalar_option_word_v1(member, false)` (plus `option_none_locals -> RT_NIL (3)`) before `box_dict_key_v1`, and rebuild `Optional(scalar)` / `Optional(Str)` members in `rebuild_tuple_key_member_v1` via `mark_any_word_v1` + `ensure_option_handle`.
2. **Forms 2 & 3 (Pushed vs declared tuple as `Dict<(i64?, text), i64>` key, both directions):**
   - **Root cause:** `ys.push((4, "p"))` on `var ys: [(i64?, text)] = []` lowered `(4, "p")` without its declared element slot type `(i64?, text)`, storing raw `4` in slot 0 while reading `ys[0]` with MIR type `Tuple([Tuple([Bool, I64]), Opaque("str")])`. In `tuple_dict_key_word_v1`, `ys[0].0` (typed `Tuple([Bool, I64])`) bypassed integer boxing (storing raw `4`), whereas `val k: (i64?, text) = (4, "p")` boxed `4` to `32` (`4 << 3`).
   - **Fix:**
     - `src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`: route `tuple_needs_slot_types_v1(element)` through `lower_expr_for_slot` in `lower_stored_element_v1` (`push`), and cover `HirExprKind.Index(base, _)` in `lower_assigned_value_v1` (`ys[i] = ...`, `d[k] = ...`).
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_array_ops_v1.spl`: route `tuple_needs_slot_types_v1(ins_elem_hir)` through `lower_expr_for_slot` in `lower_unresolved_array_insert_v1` (`insert`).
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: route `tuple_needs_slot_types_v1(slot_elem_check)` through `lower_expr_for_slot` in `lower_array_lit`.
     - Combined with `tuple_dict_key_word_v1` normalization, pushed, inserted, assigned, literal, and declared `(i64?, text)` tuples all share canonical Option-handle slot storage and identical runtime tuple dict keys.
3. **Form 4 (Empty `i64?` (`nil`/`None`) as key of `Dict<any, text>`):**
   - **Analysis (Decision 32 parity):** Verified live on both native LLVM (`exit 1 after: panic: dictionary key is absent`) and Pure-Simple HIR interpreter (`err:dictionary key is absent`). Per Decision 32 (`doc/08_tracking/bug/dict_absent_key_differs_per_lane_2026-12-24.md`, Steps 2a/2b `090adf0789` and Step 3 `ad0b322c1c`, enforced by `test/01_unit/compiler/mir/dict_absent_key_native_spec.spl` cases 32–37 and 45–48), absent keys (`nil`, `None`, `i64? = nil`/`None`) MUST stop with `"dictionary key is absent"` on every dictionary including `Dict<any, V>`. The original report compared against the Rust seed interpreter (Decision 32 Step 4, still open). Verified present `i64?` (`3`, `Some(3)`) and `text?` (`Some("k")`) keys match plain `3` and `"k"` on `Dict<any, text>`.
4. **Form 5 (Tuple `(i64?, text)` in `[any]` list printed):**
   - Already fixed on `release/1.0.0` by `#22604` (`[(3, a), 5]`) and verified to continue working with canonical Option-handle tuple slots for present (`(3, "a")`, `(Some(4), "b")`) and absent (`(None, "c")`, `(nil, "d")`) optional members (`[(3, a), (4, b), (nil, c), (nil, d), 5]`).
5. **Form 6 (`<`, `<=`, `>`, `>=` on two tuples):**
   - **Root cause:** `lower_binary_expr` had no guard for ordering comparisons on tuples, so `a < b` fell through to raw pointer comparison.
   - **Fix:** `src/compiler/50.mir/_MirLoweringExpr/expr_binary_ops_v1.spl`: in `lower_binary_expr` (`binary_reads_payload`), check `tuple_eq_arity_v1` on both operands for `Lt | LtEq | Gt | GtEq` and fail with fatal `E-MIR-TUPLE-ORDER: ordering operator \`<op>\` is not supported on tuples; compare tuple elements explicitly`.

### Pack Version Impact
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`:
  - `PASS — 16 pack(s) verified (rebuild=1 relink_only=0, 0 cycles, versions valid)`
  - `version_bump_required: 0` (reused existing `MirLowering` helpers; zero new exported APIs added).

### Test Verification (Sequential, Native LLVM via `native_program_output`)
- `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_repro_spec.spl`: **6/6 PASS** (baseline before fix: 1/6 PASS, 5/6 FAIL)
- `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_prevention_spec.spl`: **5/5 PASS**
- `test/01_unit/compiler/mir/tuple_dict_key_native_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/dict_absent_key_native_spec.spl`: **2/2 PASS** (all 59 cases)
- `test/01_unit/compiler/50.mir/any_tuple_store_spec.spl`: **5/5 PASS**
- `test/01_unit/compiler/50.mir/any_tuple_read_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/50.mir/any_tuple_typed_places_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/50.mir/any_struct_tuple_eq_repro_spec.spl`: **1/1 PASS**

### Status
- `verification_pending`: source-level MIR lowering + LLVM IR + linked native execution verified (`28/28 PASS`); final closure awaits rebuilt Stage-2 compiler binary verification.
