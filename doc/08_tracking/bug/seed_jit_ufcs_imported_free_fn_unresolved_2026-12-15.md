# Seed JIT: UFCS call of an IMPORTED free function is unresolved

- **Severity:** P3
- **Found:** 2026-12-15, PR #17529 review (stated limit, not fixed there)
- **Component:** Rust seed HIR lowering (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`,
  `ufcs_local_free_fn_callee` :2281)
- **Status:** verification_pending (fixed in source on `work/seed-fixes-wave2-20261215`)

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

## Fix (work/seed-fixes-wave2-20261215)

`import_loader.rs` records an `imported_free_fn_ufcs_sigs` row for each imported free function
with the same gates as a same-module one (non-generic, non-variadic, non-`Any` return) plus a first
parameter that resolves in the importing unit; two different imports of one name are ambiguous
(`None`). `ufcs_local_free_fn_callee` and `ufcs_free_fn_return_type` (`hir/lower/expr/mod.rs`)
consult it only when the name has no same-module row, so a local declaration wins, and the
method / field / trait-method / local-shadowing checks are unchanged. Return typing from an
imported row is used only for a user struct receiver.

Evidence (Rust, `hir::lower::import_loader::tests`):
`ufcs_of_imported_free_fn_lowers_to_direct_call` failed on the base source (`MethodCall { method:
"u_double", dispatch: Dynamic }`) and passes (`Call` of `Global("u_double")`);
`ufcs_of_imported_free_fn_keeps_method_and_local_precedence` (a receiver method of that name wins;
a same-module function wins) passes on both.

Note: the CLI `run` / JIT lanes flatten imported user and std modules into the entry unit, where the
function is "local", so the record's shape already ran on the base seed (`double=42 add=25` under
`SIMPLE_JIT_STRICT=1`). The gap was the per-module `import_loader` lowering. Not covered: an
aliased import (`use m.{f as g}`) and a function imported from an SMF symbol table (no signature).
