# Wave 5F-76 Evidence: `int_width_boxing_matrix_class_spec.spl` (Labeled Tuple `.get` Dispatch & Full 8-Width Matrix Verification)

- **Date:** 2026-12-31
- **Platform:** `linux-x86_64`
- **Branch:** `work/fix-int-width-boxing-matrix-wave5f76-20261231`
- **Base commit (`origin/release/1.0.0`):** `2bbe5ed37d`
- **Tracking record:** `doc/08_tracking/bug/db/release_compiler_spec_failures_without_record_2026-12-23.sdn` (status kept honestly `open` for the 2 remaining specs: `native_mir_selective_worker_spec.spl` and `vhdl_clocked_global_state_contract_spec.spl` Tests 3-4)
- **Rebuilt Rust seed digest (`src/compiler_rust/target/debug/simple`):** `sha256:1f58b94e128c1844209aef4c0af1fd820aa51d3f9e0d4802114d360d50fee6d2`

## 1. Root Cause

1. **Seed interpreter labeled-tuple builtin method dispatch bug (`src/compiler_rust/compiler/src/interpreter_method/mod.rs`):**
   - In the `Value::LabeledTuple { labels, values }` arm, `collections::handle_tuple_methods(...)` was accidentally nested inside `if let Some(index) = labels.iter().position(|label| label == method)`.
   - Consequently, calling any builtin tuple method (`get`, `len`, `length`, `is_empty`, `first`, `last`, `to_array`, `has`, `contains`, `index_of`, `rev`, `reverse`, `map`, `zip`, `enumerate`) on a labeled tuple such as `(left: "label", right: 9)` skipped `handle_tuple_methods` whenever no field label shared the method name, terminating with:
     `error: semantic: in call to check (declared at line 21): method get not found on type tuple (receiver value: (left: label, right: 9))`.
   - `Value::LabeledTuple` was also missing from builtin trait-impl type lookup (`interpreter_method/mod.rs`), `tuple.zip` RHS matching (`interpreter_method/collections.rs`), builtin `len(...)` (`interpreter_call/builtins.rs`), and the `in`/`not in` operator (`interpreter/expr/ops.rs`).
2. **HIR / JIT precedence asymmetry caught by dual-engine regression test (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`):**
   - The `todo 1130` labeled-tuple callable-field fallback ran after `lower_builtin_method_call` (which handles `len`) but before generic `Tuple.get` lowering (line 3360). As a result, `(get: \x: 99, f: \x: x + 1, right: 7).get(2)` called the `get` field on JIT (`99`) while invoking builtin `tuple.get(2)` on the interpreter (`7`).
3. **Negative-index safety (`src/compiler_rust/compiler/src/interpreter_method/collections.rs`):**
   - `handle_tuple_methods` `"get"` cast `eval_arg_int(...) as usize` directly; replacing this with `usize::try_from(idx)` guarantees deterministic out-of-range handling for all negative indices on every architecture.

## 2. Before-Fix Reproduction (RED)

Authority prebuilt seed `/home/yoon/dev/simple/bin/local/simple`, under `MemoryMax=5G`:

- `SIMPLE_EXECUTION_MODE=interpreter /home/yoon/dev/simple/bin/local/simple run test/01_unit/compiler/codegen/probe_int_width_boxing_matrix_jit.spl`:
  - Emitted 31 `PASS` lines through `PASS tuple_mixed_text_1`, then failed at `tlabeled.get(1)` (exit 1):
    `error: semantic: in call to check (declared at line 21): method get not found on type tuple (receiver value: (left: label, right: 9))`
- `SIMPLE_EXECUTION_MODE=jit /home/yoon/dev/simple/bin/local/simple run test/01_unit/compiler/codegen/probe_int_width_boxing_matrix_jit.spl`:
  - 37 `PASS` lines, 0 `FAIL` lines, `INT_WIDTH_BOXING_MATRIX PROBE: DONE` (exit 0).
- `SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/codegen/int_width_boxing_matrix_class_spec.spl`:
  - `SPEC FILE VERDICT: test/01_unit/compiler/codegen/int_width_boxing_matrix_class_spec.spl outcome=ERROR declared>=2 executed=2 passed=1 failed=1 skipped=0 blocked=0 dropped=0`
  - `Results: 2 total, 1 passed, 1 failed` (exit 1).

## 3. Changes Made

- `src/compiler_rust/compiler/src/interpreter_method/mod.rs`:
  - Dispatch `collections::handle_tuple_methods(values, ...)` before checking `labels.iter().position(...)` on `Value::LabeledTuple`, matching HIR lowering order and the existing comment.
  - Include `Value::LabeledTuple { .. }` alongside `Value::Tuple(_)` in builtin trait-impl dispatch (`&["tuple", "Tuple"]`).
- `src/compiler_rust/compiler/src/interpreter_method/collections.rs`:
  - Use `usize::try_from(idx)` in `handle_tuple_methods` `"get"` so negative and out-of-range indices deterministically return `Value::Nil`.
  - Accept `Value::LabeledTuple` as the right-hand tuple argument to `zip`.
- `src/compiler_rust/compiler/src/interpreter_call/builtins.rs`:
  - Support `Value::LabeledTuple` in builtin `len(...)`.
- `src/compiler_rust/compiler/src/interpreter/expr/ops.rs`:
  - Support `Value::LabeledTuple` in the `in` / `not in` operator.
- `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`:
  - Guard the `todo 1130` labeled-tuple callable-field fallback with `!is_builtin_tuple_method` so all builtin tuple methods (`len`, `length`, `is_empty`, `get`, `first`, `last`, `to_array`, `has`, `contains`, `index_of`, `rev`, `reverse`, `map`, `zip`, `enumerate`) take precedence over same-named labels consistently on both engines.
- `src/compiler_rust/compiler/tests/tuple_get_and_int_width_matrix.rs`:
  - Dual-engine (`interpreter` + Cranelift `jit`) regression tests covering labeled/unlabeled `tuple.get` (valid, out-of-range, negative index, builtin-over-label precedence, callable label fallback, `len`, `in`, `zip`) and all 8 integer widths (`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, signed negative + unsigned high-bit values) across all 4 erased-slot boundaries (`array literal`, `returned array literal`, `push`, `unlabeled + labeled tuple.get`) plus `bool` preservation.

## 4. Post-Fix Verification (GREEN)

### Rust Regression Tests (`MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
- `cargo test -p simple-compiler --test tuple_get_and_int_width_matrix`: **2/2 PASS** (`all_eight_int_widths_roundtrip_across_all_erased_slot_boundaries_on_both_engines`, `labeled_and_unlabeled_tuple_get_and_builtins_work_on_both_engines`).
- `cargo test -p simple-compiler --test non_callable_callee`: **47/47 PASS** (including all 3 `labeled_tuple` tests).

### Live Probe & Spec Verification (`MemoryMax=5G`, rebuilt seed `sha256:1f58b94e128c`)
- `SIMPLE_EXECUTION_MODE=interpreter "$SEED" run test/01_unit/compiler/codegen/probe_int_width_boxing_matrix_jit.spl`:
  - **37/37 PASS**, **0 FAIL**, `INT_WIDTH_BOXING_MATRIX PROBE: DONE` (exit 0).
- `SIMPLE_EXECUTION_MODE=jit "$SEED" run test/01_unit/compiler/codegen/probe_int_width_boxing_matrix_jit.spl`:
  - **37/37 PASS**, **0 FAIL**, `INT_WIDTH_BOXING_MATRIX PROBE: DONE` (exit 0).
- Full 8-width matrix probe (72 checks: signed negative + unsigned high-bit across all 8 widths and all 4 boundaries including both unlabeled and labeled tuples):
  - `interpreter`: **72/72 PASS**, `FULL MATRIX DONE` (exit 0).
  - `jit`: **72/72 PASS**, `FULL MATRIX DONE` (exit 0).
- `SIMPLE_BIN="$SEED" "$SEED" test test/01_unit/compiler/codegen/int_width_boxing_matrix_class_spec.spl`:
  - `SPEC FILE VERDICT: test/01_unit/compiler/codegen/int_width_boxing_matrix_class_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
  - **2/2 PASS** (0 spec modifications).
- Sibling codegen matrix specs against rebuilt seed:
  - `test/01_unit/compiler/codegen/tuple_destructuring_assign_class_spec.spl`: **2/2 PASS**.
  - `test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl`: **3/3 PASS**.
  - `test/01_unit/compiler/codegen/packed_array_copy_roundtrip_spec.spl`: **5/5 PASS**.

## 5. Governance & Tracking Verification

- Disjoint from `src/compiler/50.mir/`, `src/lib/gc_async_mut/gpu/`, and frozen `src/os/`.
- Zero `nil` added outside `unsafe`, zero at-sign characters in commit message or newly added tracking/evidence lines, hyphenated `linux-x86_64` throughout.
- `doc/08_tracking/bug/db/release_compiler_spec_failures_without_record_2026-12-23.sdn` resealed to strictly 1 `.csm` sidecar via `scripts/check/reseal-sdn-crc32.shs`.
- Carbon pack plan check confirms `version_bump_required: 0`.
