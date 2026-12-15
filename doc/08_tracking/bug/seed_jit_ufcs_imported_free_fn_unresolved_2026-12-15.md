# Seed JIT: UFCS call of an IMPORTED free function is unresolved

- **Severity:** P3
- **Found:** 2026-12-15, PR #17529 review (stated limit, not fixed there)
- **Component:** Rust seed HIR lowering (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`,
  `ufcs_local_free_fn_callee` :2281)
- **Status:** open (filed only)

## Reproduction

`recv.f(args)` where `f` is a free function imported with `use m.{f}` (not declared in the
calling module), and the receiver's type has no method or field `f`:

- interpreter: resolves `f` from the function table (UFCS) and runs it;
- seed JIT: `Runtime error: Function 'T.f' not found` (dynamic `T.f` dispatch).

## Cause

PR #17529's JIT UFCS rewrite (`recv.f(args)` -> `f(recv, args)`) consults
`local_free_fn_ufcs_sigs`, which only holds the module's own non-generic free functions with a
declared first parameter. Imported free functions have no entry, so the call falls through
to the dynamic method dispatch that never had UFCS.

## Direction

Feed imported free-function signatures (`imported_function_names` / the imported parameter
rows) into the same gate, keeping its method/field/shadowing checks.
