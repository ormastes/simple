# Wave M1 Fix & Verification Evidence — Seed JIT Non-Local `f64?` `unwrap_or` (2026-12-21)

- **Lane:** Wave M1 (`work/rel100-carbon-wave-m1-rust-f64-unwrap-or-20261221`)
- **Base commit (`M_BASE`):** `de1317e686e168f694df64385c4bd6a212204d8d`
- **Host / environment:** `linux_aarch64`
- **Session ID:** `wave-m1-rust-f64-unwrap-or`
- **Bug:** `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27` (`P2`) — **CLOSED (P2)**
- **Rebuilt bootstrap seed SHA-256 (`M1_NEW_SEED_SHA`):** `5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a`

## Root Cause & Minimal Fix

Previously, `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` lowered `unwrap_or(d)` through the typed exact-payload coalesce (`if rt_is_some(r): rt_unwrap_or_self(r) else: d`) only when:
- `receiver.ty` was `optional_inner` (`f64?` / `f32?`, excluding `Option<f64>` / `Option<f32>`),
- `receiver.kind` was a plain `HirExprKind::Local(_)`, and
- `args[0]` was a float literal or identifier.

Non-local receivers (`mk(0.1).unwrap_or(9.0)`, `h.a.unwrap_or(9.0)`) and non-trivial default expressions (`c.unwrap_or(def_fn())`) fell through to dynamic `rt_unwrap_or_value`, dropping the low 3 IEEE-754 mantissa bits (`4591870180066957722 -> 4591870180066957720`, printing `0.09999999999999998` instead of `0.1`).

### Changes

1. `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`:
   - Generalize the typed float-option `unwrap_or` coalesce guard to cover `f64?`, `f32?`, `Option<f64>`, and `Option<f32>`, any receiver expression (binding non-local receivers once via `LetIn` local `$float_opt_unwrap_or_subject`), and any compatible float default expression (`F64`/`F32` for `f64?`, `F32` or float literal `F64` for `f32?`), reusing the already-lowered `hir_args[0]` inside `else_branch` so the default evaluates lazily only on `None` (matching interpreter semantics in `interpreter_method/special/types.rs`).
   - Plain `HirExprKind::Local(_)` receivers still omit `LetIn` and remain zero-allocation inline `(tag, bits)` pairs in `mir/float_option_inline.rs`.
2. `src/compiler_rust/compiler/src/mir/float_option_inline.rs`:
   - Added unit test `unwrap_or_on_nonlocal_float_option_forms_is_a_typed_coalesce` asserting that call-result `f64?`/`Option<f64>`, struct-field `h.a`, local with `def_fn()`, and field with `def_fn()` never reach dynamic `unwrap_or`/`rt_unwrap_or_value`, branch for lazy default evaluation, and keep local receivers allocation- and call-free.
3. `test/01_unit/compiler/jit/seed_jit_f64_option_nonlocal_unwrap_or_spec.spl`:
   - Strict-JIT regression guard using `std.spec.engine_probe.run_under_engine`, restoring `SIMPLE_JIT_STRICT` via `env_remove_process`, trimming trailing path separators from `get_temp_dir()`, unique PID+microsecond temp dir cleaned before every `expect(...)`, zero `W-STR-BRACE-001`/`002`, built-in matchers only, and asserting no interpreter fallback.
   - Covers `mk(x).unwrap_or(9.0)`, `mko(x).unwrap_or(9.0)`, `h.a.unwrap_or(9.0)`, `h.b.unwrap_or(9.0)`, `c.unwrap_or(def_fn())`, `co.unwrap_or(def_fn())`, `mk(x).unwrap_or(def_fn())`, `h.a.unwrap_or(def_fn())`, exact 64-bit IEEE-754 bits for `0.1` (`4591870180066957722`), denormals (`1`, `2`, nil-word `3`), `9`, `-0.0`, `+inf`, and `NaN` payloads, `None`/`nil` fallback, single receiver evaluation, lazy `def_fn()` evaluation, and `f32?` parity on strict JIT.

## Verification Results

### Rust Unit Tests (`simple-compiler`, `--no-default-features --lib`, `CARGO_BUILD_JOBS=2`)

- `float_option_inline`: `10 passed; 0 failed; 0 ignored; 0 measured; 6316 filtered out` (`RC=0`, `0.02s`).
- `unwrap_or`: `13 passed; 0 failed; 0 ignored; 0 measured; 6313 filtered out` (`RC=0`, `0.02s`).

### Bootstrap Seed Rebuild

- Command: `cargo build --profile bootstrap --bin simple` (`CARGO_BUILD_JOBS=2`, `MemoryMax=8G`).
- Finished cleanly in `3m 46s`.
- Artifact SHA-256: `5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a`.

### Live Rebuilt-Seed Spec Verification (`SIMPLE_RUST_SEED_WARNING=0`)

- `test/01_unit/compiler/jit/seed_jit_f64_option_nonlocal_unwrap_or_spec.spl` (default `TMPDIR`): `2 total, 2 passed, 0 failed` (`RC=0`, zero `W-STR-BRACE` in spec).
- `test/01_unit/compiler/jit/seed_jit_f64_option_nonlocal_unwrap_or_spec.spl` (`TMPDIR=/tmp/`): `2 total, 2 passed, 0 failed` (`RC=0`).
- `test/01_unit/language/f64_option_inline_layout_spec.spl`: `7 total, 7 passed, 0 failed` (`RC=0`).
- `test/01_unit/language/f64_option_some_print_sink_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/jit/seed_jit_explicit_f64_option_some_readers_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).

## CU-015 Close Evidence

- `reproducer=test/01_unit/compiler/jit/seed_jit_f64_option_nonlocal_unwrap_or_spec.spl`
- `prevention=test/01_unit/compiler/jit/seed_jit_explicit_f64_option_some_readers_spec.spl`
