# Seed HIR: generic `Result` passthrough erased `T` and closure `?` recorded whole `Result` as early return

**Status:** FIXED (P1)
**Fixed in:** PR #18451 (`430c70a7f5b`).

## Symptom

Two valid `Result` patterns failed seed HIR lowering with fatal `E1003` (`Result vs Result`), blocking `simple run src/app/orchestrator/main.spl`:
1. Generic `fn passthru<T>(r: Result<T, E>, ...) -> Result<T, E>` erased `T` to `any` inside lambdas.
2. `?` early returns inside closures recorded the whole `Result<Ok, Err>` instead of `Result<any, Err>`, rejecting differing `Ok` types with matching `Err`.

## Verification

Verified at `3f2c6fbd5ae6c8b8398c120e80afb90a76a15fa5` on rebuilt bootstrap seed (`/tmp/carb-hi-H1-target/bootstrap/simple`, sha256 `01533eebc68f236fdebeaa0aa26946a744f1fbfa64837eddbfdb4c8dc3353c47`):
- `cargo test -p simple-compiler --lib hir::lower::tests::result_fn_value_identity_tests`: 8/8 passed
- `test/01_unit/compiler/hir/generic_result_passthrough_closure_try_spec.spl`: 2/2 passed
- `test/01_unit/compiler/hir/generic_result_passthrough_closure_try_prevention_spec.spl`: 3/3 passed
