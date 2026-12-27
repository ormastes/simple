# Lane W3-SORT-ARRAYFILL-P1 Evidence — Collection Sort / Plain-Record Order / `array.fill` & `array.sort_by` (`release/1.0.0`)

- **Date:** 2026-12-27
- **Lane:** `W3-SORT-ARRAYFILL-P1` (`work/rel100-w3-sort-arrayfill-p1-20261227`)
- **Host:** `linux_x86_64`
- **Base Commit:** `91aad1c4c3` (`origin/release/1.0.0`)
- **Tracked Bug IDs (3 P1s):**
  1. `sort_of_units_leaves_the_order_unchanged_2026-12-25` (`P1`, shard status `blocked`)
  2. `sort_of_plain_records_leaves_the_order_unchanged_2026-12-26` (`P1`, shard status `blocked`)
  3. `array_fill_differs_by_lane_2026-12-25` (`P1`, shard status `blocked`)
- **Single-Writer Rule:** Did NOT modify `doc/08_tracking/bug/bug_db.sdn` or `doc/08_tracking/bug/db/*.sdn`. Recommended single-writer dispositions are recorded below.

---

## 1. Per-Bug Audit, Root Causes & Fixes

### 1.1 `sort_of_units_leaves_the_order_unchanged_2026-12-25`

- **Prior State:**
  - HIR interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`) was already fixed (`interpreter_sort_units_repro_spec.spl` 5/5 PASS, `interpreter_sort_units_prevention_spec.spl` 3/3 PASS).
  - Native MIR lowering (`50.mir`) still routed `[Unit].sort()` -> `rt_sort` and `[Unit].sorted()` -> `rt_array_sorted`, where C runtime comparators compare tagged primitives and return `Equal` for one-field unit struct pointers, leaving `[Dist]` / `[Temp]` / `[Label]` / `[Big]` unsorted. `min()` / `max()` in `lower_array_min_max_inline` rejected unit elements with an unsupported-order error.
- **Fix Applied (`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`, `method_calls_literals.spl`):**
  - Added unified element-orderability classification (`mir_array_order_owner_v1`, `mir_unorderable_elem_name_v1`, `mir_elem_needs_inline_sort_v1`), recursive `<` emission (`emit_ordered_lt_v1`), and an in-place stable O(n log n) bottom-up merge sort (`lower_array_stable_merge_sort_v1`) backed by `rt_array_copy` + shallow `rt_array_free`.
  - For any `unit` / `newtype` layout (`layout_is_unit_v1`), `emit_ordered_lt_v1` extracts field 0 with its concrete field MIR type (`Opaque("str")` for `text`, unsigned `U64`/`U32`/`U16`/`U8` -> LLVM `ult`, floats -> `olt`, signed ints -> `slt`, `bool`, `char`) or delegates to the unit's own `__lt__` if explicitly declared.
  - Wired `sort()`, `sorted()`, `min()`, and `max()` through this shared path while keeping `rt_sort` / `rt_array_sorted` fast paths for plain numeric/text arrays.
- **Recommended Single-Writer Disposition:** **`CLOSE`** (all interpreter and native MIR/LLVM code fixes are complete and verified via real LLVM+C-runtime native execution; if strict post-bootstrap Stage 2 binary replay is desired per `blk_native_unit_sort`, **`MOVE TO VP`** for replay on the next Stage 2 artifact).

`close_evidence reproducer=test/01_unit/compiler/mir/native_sort_units_spec.spl prevention=test/01_unit/compiler/backend/interpreter_sort_units_prevention_spec.spl`

---

### 1.2 `sort_of_plain_records_leaves_the_order_unchanged_2026-12-26`

- **Prior State:**
  - Reviewer Decision 2026-12-26 (`a7339eed7e3cfb0a3`): `sort`, `sorted`, `min`, and `max` must be a compile error in every lane unless the element type has an order (integers, floats, text, bool, char, a unit by its field, a tuple of ordered types, or a record/class declaring its own `<`), with a message naming the type and the cure (`declare < on '<T>' or use sort_by`).
  - HIR interpreter (`interpreter_control.spl`) and Stage 4a `simple-debug run` already enforced this at interpretation time (`array.sorted() over element type 'Pt' without an order; declare < on 'Pt' or use sort_by`), verified by `interpreter_sort_plain_records_repro_spec.spl` (3/3 PASS) and `interpreter_sort_plain_records_prevention_spec.spl` (5/5 PASS).
  - HIR (`20.hir`) lacked compile-time refusal, and native MIR (`50.mir`) still silently called `rt_sort` / `rt_array_sorted` on plain records (printing `945 945`) and lacked native support for `__lt__`, `bool`, `char`, and tuples of ordered types.
- **Fix Applied:**
  - **HIR (`src/compiler/20.hir/hir_lowering/_Items/module_build.spl`):** Added post-lowering `check_array_order_methods_v1(built)` (runs after all `impl` blocks are lowered so forward `impl T: fn __lt__` declarations are visible). Rejects `sort()`, `sorted()`, `min()`, and `max()` over locally-defined unorderable structs/classes/enums (and tuples containing them) with `"array.{method}() over element type '{bad}' without an order; declare < on '{bad}' or use sort_by"`.
  - **Native MIR (`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`, `method_calls_literals.spl`):**
    - `lower_array_order_sort_v1` and `lower_array_min_max_inline` refuse unorderable element types (plain structs/classes/enums without `__lt__`, Option/Result/Array/Dict/Function, tuples containing unorderable types) via `builtin_extra_fail_closed` with `"unsupported in stage2: array.{method}() over element type '{bad}' without an order; declare < on '{bad}' or use sort_by"` (preserving `array_slice_min_max_lowering_spec.spl` 15/15 PASS and `min`/`max` bool refusal parity with `interpreter_accessor_place_spec.spl:235`).
    - Supports native `sort()`, `sorted()`, `min()`, and `max()` for structs & classes declaring `__lt__` (calling `a.__lt__(b)` directly; `max()` calls `best.__lt__(element)` so only `__lt__` is required and ties keep the first element), `bool` (`(not a) and b` for `sort()`/`sorted()`, avoiding LLVM `i1` signedness), `char`, and lexicographical tuples of ordered types, all with stable O(n log n) merge sort.
- **Recommended Single-Writer Disposition:** **`CLOSE`** (HIR compile-time check, HIR interpreter, Stage 4a `simple-debug run`, and native MIR/LLVM lanes all verified).

`close_evidence reproducer=test/01_unit/compiler/mir/native_sort_plain_records_spec.spl prevention=test/01_unit/compiler/backend/interpreter_sort_plain_records_prevention_spec.spl`

---

### 1.3 `array_fill_differs_by_lane_2026-12-25`

- **Prior State:**
  - HIR interpreter (`interpreter_control.spl`) already fixed for both `fill` and `sort_by` (`interpreter_array_fill_sort_by_spec.spl` 14/14 PASS).
  - Stage 4a self-hosted binary (`/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug run`) ALREADY outputs `[0, 0, 0]` for `test/fixtures/repro/vpclean_r2d/array_fill.spl` and `[1, 2, 3]` for `test/fixtures/repro/vpclean_r2d/array_sort_by.spl`, clearing `blk_stage_run`.
  - Native MIR `array.fill(value)` was already lowered (`native_array_fill_spec.spl` 11/11 PASS).
  - Remaining gaps in `blk_code_fill_native` and investigation log 4:
    1. Native MIR had no `array.sort_by(cmp)` lowering (failed with `unresolved method call: sort_by`).
    2. `is_mutating_method` in `switch_operators_calls.spl` listed `fill` but omitted `sort_by`.
    3. `cw_is_mutating_method` in `src/compiler/10.frontend/core/capture_write_check.spl` (`W-CAPTURE-MUTATION`) omitted both `fill` and `sort_by`.
    4. Bootstrap-only Rust seed `run --mode=jit` fails loudly with `Runtime error: Function 'Array.fill' not found` / `Function 'Array.sort_by' not found` (does not silently produce wrong data).
- **Fix Applied:**
  - **Native MIR (`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`, `method_calls_literals.spl`):** Added `lower_unresolved_array_sort_by_v1` dispatched before the deferred-writeback safety net (Decision 49 compliant). Validates 2-parameter comparator arity (refuses 1-param lambdas and 1-param named functions with the canonical `sort_by takes a comparison with two parameters...` error), supports inline 2-param lambdas, direct named functions, and closure values with both `i64` (`< 0`) and `bool` comparators, handles tagged slots as well as packed `[f64]`, `[u64]`, and `[u8]` storage, performs stable O(n log n) in-place merge sort, emits receiver writeback (`emit_method_writeback`), and returns the receiver for chaining (`a.sort_by(...).push(4)`).
  - **Mutating-method registries:** Added `case "sort_by": true` to `is_mutating_method` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` and added `"fill"` and `"sort_by"` to `cw_is_mutating_method` in `src/compiler/10.frontend/core/capture_write_check.spl`.
- **Recommended Single-Writer Disposition:** **`CLOSE`** (all shipped pure-Simple lanes — HIR interpreter, Stage 4a self-hosted `run`, and native MIR/LLVM for both `fill` and `sort_by` plus mutating-method/capture-write guards — are fixed and verified; bootstrap-only Rust seed `--mode=jit` fails loudly rather than silently corrupting data. If seed-JIT parity is explicitly gated for 1.0.0, **`MOVE TO VP`**).

`close_evidence reproducer=test/01_unit/compiler/mir/native_array_sort_by_spec.spl prevention=test/01_unit/compiler/mir/native_array_fill_spec.spl`

---

## 2. Modified & Added Files

- `src/compiler/10.frontend/core/capture_write_check.spl`
- `src/compiler/20.hir/hir_lowering/_Items/module_build.spl`
- `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
- `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`
- `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`
- `test/01_unit/compiler/mir/native_sort_units_spec.spl` (new)
- `test/01_unit/compiler/mir/native_sort_plain_records_spec.spl` (new)
- `test/01_unit/compiler/mir/native_array_sort_by_spec.spl` (new)
- `doc/08_tracking/evidence/w3_sort_arrayfill_p1_2026-12-27.md` (this receipt)

---

## 3. Verification Receipts

### 3.1 Passing `_spec.spl` Suites (13 Distinct Spec Files, 77/77 Examples Passed)

| Bug(s) | Spec Path | Lane | Result | Counts |
|---|---|---|---|---|
| Bug 1 | `test/01_unit/compiler/backend/interpreter_sort_units_repro_spec.spl` | HIR interpreter | PASS | `5/5` |
| Bug 1 | `test/01_unit/compiler/backend/interpreter_sort_units_prevention_spec.spl` | HIR interpreter | PASS | `3/3` |
| Bug 1 | `test/01_unit/compiler/mir/native_sort_units_spec.spl` | Native LLVM + C runtime | PASS | `4/4` |
| Bug 1 | `test/01_unit/compiler/mir/newtype_unit_record_native_repro_spec.spl` | Native LLVM + C runtime | PASS | `1/1` |
| Bug 2 | `test/01_unit/compiler/backend/interpreter_sort_plain_records_repro_spec.spl` | HIR interpreter | PASS | `3/3` |
| Bug 2 | `test/01_unit/compiler/backend/interpreter_sort_plain_records_prevention_spec.spl` | HIR interpreter | PASS | `5/5` |
| Bug 2 | `test/01_unit/compiler/mir/native_sort_plain_records_spec.spl` | HIR + Native LLVM + C runtime | PASS | `5/5` |
| Bug 2 | `test/01_unit/compiler/50.mir/array_slice_min_max_lowering_spec.spl` | HIR + MIR lowering | PASS | `15/15` |
| Bug 3 | `test/01_unit/compiler/backend/interpreter_array_fill_sort_by_spec.spl` | HIR interpreter | PASS | `14/14` |
| Bug 3 | `test/01_unit/compiler/mir/native_array_fill_spec.spl` | Native LLVM + C runtime | PASS | `11/11` |
| Bug 3 | `test/01_unit/compiler/mir/native_array_sort_by_spec.spl` | Native LLVM + C runtime + capture_write_check | PASS | `5/5` |
| Bug 3 | `test/01_unit/compiler/backend/sort_by_key_function_repro_spec.spl` | HIR interpreter | PASS | `3/3` |
| Bug 3 | `test/01_unit/compiler/backend/sort_by_key_function_prevention_spec.spl` | HIR interpreter | PASS | `3/3` |

*(13 distinct `_spec.spl` files, 77/77 examples passed, 0 failed.)*

### 3.2 Stage 4a `simple-debug` & Bootstrap Seed JIT Probes

| Probe | Command | Observed Output |
|---|---|---|
| Stage 4a `array_fill.spl` | `SIMPLE_LIB=src SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 .../p4a-seed-eecfd67a/simple-debug run test/fixtures/repro/vpclean_r2d/array_fill.spl` | `[0, 0, 0]` (exit 0; clears `blk_stage_run`) |
| Stage 4a `array_sort_by.spl` | `SIMPLE_LIB=src SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 .../p4a-seed-eecfd67a/simple-debug run test/fixtures/repro/vpclean_r2d/array_sort_by.spl` | `[1, 2, 3]` (exit 0; clears `blk_stage_run`) |
| Stage 4a `sort_plain_records.spl` | `SIMPLE_LIB=src SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 .../p4a-seed-eecfd67a/simple-debug run test/fixtures/repro/rel100_c21f_c/sort_plain_records.spl` | `Interpret error ... array.sorted() over element type 'Pt' without an order; declare < on 'Pt' or use sort_by` |
| Bootstrap seed JIT `array_fill.spl` / `array_sort_by.spl` | `SIMPLE_LIB=src .../rust-target/bootstrap/simple run --mode=jit ...` | Fails loudly: `Function 'Array.fill' not found` / `Function 'Array.sort_by' not found` (bootstrap-only seed JIT) |
