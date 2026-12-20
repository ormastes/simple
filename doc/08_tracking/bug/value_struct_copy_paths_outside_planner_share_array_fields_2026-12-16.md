# JIT: six value-struct copy paths share array fields with their source

**Filed:** 2026-12-16 (Fable review of PR #17692)
Status: CLOSED (P2) — verified on tip-rebuilt Rust seed (2026-12-21)
**Severity:** P2
**Area:** Rust seed MIR lowering (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`, `src/compiler_rust/compiler/src/mir/lower/lowering_expr_collection.rs`)
**Regression Suite:** `src/compiler_rust/compiler/tests/value_struct_copy_paths.rs`

## Summary

Six value-struct copy paths on the Rust seed Cranelift JIT lane shared array-field buffers with their source while the tree-walk interpreter gave value semantics:

1. Single-element array literal `[v]`: `val v = V(data: [1, 2], n: 0); var xs = [v]; xs[0].data[0] = 9; v.data[0] * 10 + xs[0].data[0]` (expected `19`, was `99`).
2. Multi-element array literal `[v, u]` with distinct value-struct places (expected `19`, was `99`).
3. Escaping struct literal `fn keep(v: V) -> W: W(a: v, b: v)` through a by-value parameter (expected `119`, was `999`).
4. Class getter `fn get() -> V: self.v` returning a value-struct field (expected `19` / `91`, was `99`).
5. Nested array field `struct R: rows: [[i64]]` (expected `1948`, was `9988`).
6. Nested value-struct array field `struct H: items: [V]` (expected `1957`, was `9977`).

## Fix History

- **2026-12-18 (`work/rel100-p2-valstruct-copy-20261218`):** Fixed cases (2)-(6) in `stored_array_copy.rs`, `lowering_expr_collection.rs`, `lowering_expr_call.rs`, `lowering_stmt.rs`, and `lowering_expr_method.rs`.
- **2026-12-20 (`work/rel100-cplan-rust-p2-20261220`, `13ee08d35ef97bb8a913d9701f674d0fd7fa990d`):** Fixed remaining case (1) `[v]` single-element array literal:
  - Enabled value-struct array-field copy planning (`struct_copied`) for single-element array literals `[v]` (and `[bx.get()]`) in `stored_array_copy.rs` and consumed planned `struct_array_copies` in `lowering_expr_collection.rs` regardless of literal length.
  - Exempted pointer-identity / transient-promotion calls (`is_pointer_identity_callee`, e.g. `promote_and_release_transient_owner_roots([self.builder])`, `rt_transient_heap_promote([owner])`) in `plan_expr` so transient root carrier literals never clone live heap handles.
  - Preserved 0-copy elision on read-only `[v]` loops (`ro_single_lit_loop`, `ro_loops`) and single-mention non-array-bearing value structs (`jit_error_paths_parity::array_literal_single_place_aliases_and_dup_copies`).

## Verification (`13ee08d35ef97bb8a913d9701f674d0fd7fa990d`, `linux_aarch64`)

- `cargo test -p simple-compiler --test value_struct_copy_paths`: **9/9 PASS** (all 6 cases `(1)-(6)` + 0-copy linear-cost prevention + elided base-cost + wide recursive container copy)
- `cargo test -p simple-compiler --test stored_array_values`: **20/20 PASS**
- `cargo test -p simple-compiler --lib -- mir::lower::tests::stored_array_copy_tests`: **115/115 PASS** (2 ignored)
- Related MIR suites: `fresh_array_local_release` **39/39 PASS**, `stored_array_arg_passed_twice` **11/11 PASS**, `struct_param_copy_exit_free` **11/11 PASS**, `value_struct_container_field_alias` **7/7 PASS**, `value_struct_copy_guard_and_elision` **16/16 PASS**, `value_struct_copy_presence_guard` **2/2 PASS**
- `cargo test -p simple-driver --test jit_error_paths_parity -- array_literal_`: **3/3 PASS**
- Kept `verification_pending` (`configuration_specific`: `stage=seed`, `execution=jit`, `backend=cranelift`) pending rebuild/redeploy of `bin/local/simple`.

## Verification & Closure 2026-12-21 (Wave D2, `linux_aarch64`, `ee6f21705fc44e07cd26ba3d9a89d8d88920fe52`, tip seed `sha256: 49bb6f40161b9c70cd3aa76e5cfc8dfee50010a8c893c711fb147e91601d1b8d`)

- `cargo test -p simple-compiler --test value_struct_copy_paths`: **9/9 PASS** (`0.24s`).
- Live Cases (1)–(6) on tip-rebuilt seed: `INTERP` and `STRICT_JIT` (`SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1`) both output `c1=19 c2=19 c3=119 c4=19 c5=1944 c6=1944`.
- System specs on tip-rebuilt seed: `value_struct_shared_array_field_spec.spl` **15/15 PASS**, `value_struct_container_field_alias_spec.spl` **3/3 PASS**.
- Put-back fixtures (`builder_loop`, `window_shapes`, `accumulator_shapes`): exact JIT==interp parity and linear 4x growth (`16256 -> 65408`).
- Transitioned `verification_pending -> closed` (`doc/08_tracking/evidence/wave_d2_seed_verify_closures_2026-12-21.md`).
