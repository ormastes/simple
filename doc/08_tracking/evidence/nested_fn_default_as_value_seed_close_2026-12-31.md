# Seed Verification & Closure Evidence: `nested_fn_default_as_value_wrong_in_jit_2026-12-31`

- **Bug ID:** `nested_fn_default_as_value_wrong_in_jit_2026-12-31`
- **Severity:** P2
- **Disposition:** `fixed` (`status: closed`, honest `stage=seed` Tracking v2 closure)
- **Date:** 2027-01-01
- **Environment:** `linux-x86_64`
- **Base / Source SHA:** `ee31f5bf7008b87296da8283c3998c192d575642` (on `release/1.0.0`, incorporating original HIR fix commit `6fe65faafee6f35090a6a08cf641ecd4f5be3c9b`)
- **Rebuilt Seed Binary:** `src/compiler_rust/target/release/simple` (`cargo build --manifest-path src/compiler_rust/Cargo.toml --release --bin simple`, `CARGO_BUILD_JOBS=2`, `MemoryMax=8G`)
- **Seed Binary SHA-256:** `sha256:cb637869de0adb3fbda96310e4e398d814ff74550e29dcf9d76f173459af82f7`

## Root Cause & Implementation Audit

In `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`, `Node::Function(f)` lowers a non-recursive nested `fn` into an immutable `Node::Let` binding initialized with `Expr::Lambda`. Before commit `6fe65faafee6f35090a6a08cf641ecd4f5be3c9b`, `Node::Function` explicitly removed the nested function's local slot from `ctx.default_lambda_slots`, allowing value-uses of a nested `fn` with parameter defaults to reach native/JIT codegen where indirect calls cannot supply omitted parameter defaults (producing `24` instead of `30`).

Audit of the current HIR lowering implementation across:
- `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`lower_node` inserts any immutable lambda/nested-`fn` slot with parameter defaults into `ctx.closure_param_defaults` and `ctx.default_lambda_slots`; `Node::Function` no longer strips it from `ctx.default_lambda_slots`)
- `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` (`Expr::Identifier` checks `!std::mem::take(&mut ctx.lowering_direct_callee)` and refuses any slot in `ctx.default_lambda_slots` with `DEFAULT_LAMBDA_AS_VALUE`)
- `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs` (`lower_call` fills omitted constant defaults for direct identifier calls from `ctx.closure_param_defaults` and sets `ctx.lowering_direct_callee = true` for the callee only)
- `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` (`DEFAULT_LAMBDA_AS_VALUE = "a lambda or nested \`fn\` with a parameter default is used as a value; native code fills the default only in a direct call of its name"`)

No remaining HIR edge-case gaps were found.

## Edge-Case Matrix Verified on Rebuilt Seed Binary

All 8 required scenarios (plus dict storage, nested-in-nested `fn`, tuple/Option value wrapping, all-args-supplied value-use, and default-free nested `fn` value-use) were verified across all 4 execution lanes:

1. **Returned as `fn() -> i64`** (`fn mk() -> fn() -> i64: fn f(x: i64 = 10) -> i64: x * 3; f; val h = mk(); print h()`):
   - Default mode (`simple run`): exit 0, stdout `30` (never `24`), clean interpreter fallback.
   - Interpreter (`--mode=interpreter`): exit 0, stdout `30`.
   - Strict JIT (`SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`): exit 1, stdout empty, stderr contains `with a parameter default is used as a value`.
   - Seed Native (`compile --native`): exit 1, no output binary, stderr contains `with a parameter default is used as a value`.
2. **Stored in a struct field (`h.f()`)**: default `30`, interpreter `30`, strict JIT refused, seed native refused.
3. **Stored in a list (`fs[0]()`)**: default `30`, interpreter `30`, strict JIT refused, seed native refused.
4. **Passed as callback argument (`apply(f)`)**: default `30`, interpreter `30`, strict JIT refused, seed native refused.
5. **Assigned to local variable (`val g = f; g()`) and stored in dict (`{"k": f}`)**: default `30`, interpreter `30`, strict JIT refused, seed native refused.
6. **Direct calls `f()` and `f(7)`** (plus multi-param `f(x, y = 10)` and lambda-wrapped direct call `\ : f(5)`):
   - Default mode, interpreter, strict JIT (zero `[jit-fallback]`), and seed native compile + run all exit 0 and print `30` / `21` (and `13` / `5` / `25`).
7. **Nested `fn` with default inside an `impl` method**:
   - Returned as value (`foo.mk()`): default `15`, interpreter `15`, strict JIT refused, seed native refused.
   - Called directly (`inner() + inner(7)` capturing `self.scale`): default `36`, interpreter `36`, strict JIT `36` (zero fallback), seed native `36`.
8. **Nested `fn` without defaults as value** and **all-args-provided indirect call**:
   - Without defaults: compiled and prints `30` across all 4 modes with zero fallback.
   - With default even when indirect call passes `h(7)`: default `21`, strict JIT refused, seed native refused.

## Executed Verification Receipts

| Criterion | Suite / Spec | Command | Result | Executed |
| :--- | :--- | :--- | :--- | ---: |
| `crit_rust_driver` | `src/compiler_rust/driver/tests/closure_default_as_value.rs` | `systemd-run --user --scope -p MemoryMax=8G env CARGO_BUILD_JOBS=1 RUSTFLAGS="-C debuginfo=0" cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test closure_default_as_value` | PASS (2/2) | 2 |
| `crit_repro` | `test/01_unit/compiler/seed/seed_nested_fn_default_as_value_repro_spec.spl` | `systemd-run --user --scope -p MemoryMax=5G env SIMPLE_FILE_WORKERS=1 SIMPLE_RUST_SEED_WARNING=0 SIMPLE_SEED_BIN=.../target/release/simple .../target/release/simple test test/01_unit/compiler/seed/seed_nested_fn_default_as_value_repro_spec.spl` | PASS (4/4) | 4 |
| `crit_prevention` | `test/01_unit/compiler/seed/seed_nested_fn_default_as_value_prevention_spec.spl` | `systemd-run --user --scope -p MemoryMax=5G env SIMPLE_FILE_WORKERS=1 SIMPLE_RUST_SEED_WARNING=0 SIMPLE_SEED_BIN=.../target/release/simple .../target/release/simple test test/01_unit/compiler/seed/seed_nested_fn_default_as_value_prevention_spec.spl` | PASS (5/5) | 5 |

Both SSpec files also passed with `SIMPLE_SEED_BIN` unset (`4/4 PASS` and `5/5 PASS`).
