# Seed HIR: `E-OPTION-UNGUARDED-ASSIGN` ignored existing presence guards (`elif` chain / `val` alias)

**Status:** FIXED (P1)
**Fixed in:** PR #18459 (`76f686b66e5`).

## Symptom

`check_unguarded_option_assign` in `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` ignored `ctx.presence_guarded`, rejecting `else` branches after an `is_none()` `elif` chain and immutable `val` aliases of guarded locals (fatal `E1003` on `engine.spl:4295`, blocking `cs_main.spl` from source).

## Verification

Verified at `3f2c6fbd5ae6c8b8398c120e80afb90a76a15fa5` on rebuilt bootstrap seed (`/tmp/carb-hi-H1-target/bootstrap/simple`, sha256 `01533eebc68f236fdebeaa0aa26946a744f1fbfa64837eddbfdb4c8dc3353c47`):
- `cargo test -p simple-compiler --lib hir::lower::tests::option_non_option_tests`: 24/24 passed
- `test/01_unit/compiler/hir/option_presence_guard_elif_val_alias_spec.spl`: 1/1 passed
- `test/01_unit/compiler/hir/option_presence_guard_elif_val_alias_prevention_spec.spl`: 1/1 passed
- `test/01_unit/compiler/type_infer/unguarded_option_assign_spec.spl`: 8/8 passed
