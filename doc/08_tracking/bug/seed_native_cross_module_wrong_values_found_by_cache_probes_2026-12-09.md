# Rust seed native-build: cross-module wrong values found by the object-cache probes

- **Date:** 2026-12-09
- **Severity:** high (silently wrong values on a COLD build; not a cache bug)
- **Status:** open
- **Found by:** the warm-vs-cold probes for the native object-cache slice holes
  (Fable review of #15607; fix branch `work/native-cache-slice-holes-20261209`).
- **Component:** Rust seed HIR lowering / codegen for cross-module calls
  (`src/compiler_rust/compiler/src/hir/lower/`, `codegen/`).

## What these are

Each probe builds a 3-module archive (`prov`, `cons`, `other`) with the
cranelift backend, links it against the core-C runtime, and prints
`cons__consume()`. The values below are from COLD builds in fresh caches, so
the object cache plays no part. Harness: `assert_warm_rebuild_matches_cold`
in `src/compiler_rust/compiler/src/pipeline/native_project/object_cache_slice_tests.rs`.

| # | prov | cons | expected | cold build prints |
|---|------|------|----------|-------------------|
| 1 | `impl Pt: static fn mk(k: f64) -> i64: return (k * 2.0) as i64` | `Pt.mk(3)` | 6 | 0 (the `i64` form prints 6) |
| 2 | `type Num = i64` and `fn provide2(k: Num) -> i64: return (k as i64) * 2` | `provide2(3)` | 6 | 48 (with `type Num = f64`: 0) |
| 3 | `struct Pt: x: i64, y: i64 = 5`, facade `use prov.{Pt as P}; export P` | `P(x: 1).y` | 5 | 3 (the nil tag) |
| 4 | `trait Coder: fn code(self) -> i64: return 7` (default method), `impl Coder for Pt` | `p.code() as i64` | 7 | 3 |
| 5 | `enum Mode: A = 1, B = 2` | `Mode.B as i64` | 2 | a pointer-sized value that differs per build |
| 6 | `fn compute() -> i64: return 11`, `val B = compute()`, `struct Pt: x: i64, y: i64 = B` | `Pt(x: 1).y` | 11 | 0 (same with 16) |

Case 3 is the open half of
`native_struct_field_default_dropped_on_reexport_2026-10-25.md`: a type reached
through an ALIAS gets no `register_struct`, and the global-layout fallback is
keyed by the declared name, so the alias spelling finds no defaults.

## Fixed on the same branch (for reference, not open)

`y: i64 = B` with `val B = 11` in the declaring module, built as `Pt(x: 1)` in
another module, printed 1. The constructing module lowered the default `B` in
its own scope, where it is an untyped global, and the raw word went through a
tagged-value decode (cold sweep: 8 -> 1, 11 -> 1, 16 -> 2, while 0-3, 12, 13
and 100 survived). The same module and a fully local struct printed the right
value. The import loader now resolves a bare literal `val`/`const` field
default of the declaring file to its literal
(`resolve_imported_field_defaults`, the rule imported free-function defaults
already follow). A default naming a NON-literal global still lowers in the
constructing scope and is wrong: row 6.

## Next step

Reduce each row to a single-module vs cross-module pair, then compare the
caller's lowered HIR/MIR between the two.
