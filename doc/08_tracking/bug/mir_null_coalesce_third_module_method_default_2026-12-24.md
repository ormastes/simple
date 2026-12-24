# `a.m(x) ?? a.n(x)` is rejected when the methods' `impl` is in a third module

- Status: VERIFICATION PENDING (fix in source at `expr_dispatch.spl:1806`; `third_module_method_coalesce_default_spec.spl` 4/4 on `linux_aarch64` tip seed; close after a Stage 2 gate compiles `expr_dispatch.spl`)
- Severity: P1 (stops the Stage 2 compiler-test gate)
- Found: 2026-12-23, macOS arm64, release/1.0.0 `fe59ff72e7d`. Not platform specific.

## Symptom

`compiler_cli_build` stopped after 649 units:

```
MIR lowering error: null coalesce fallback does not match declared record owner
  at src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:4545:77
```

The line, new in `ecd299cff3f`, is
`self.enum_match_expr_type(base) ?? self.declared_container_read_type(base) ?? self.receiver_declared_type(base)`.
All three methods return `HirType?`. The Stage 2 built from `67a0e56aaf4`, before
that line existed, rejects the same shape, so the compiler defect is older.

## Cause

`null_coalesce_optional_fallback_type` asks `enum_match_expr_type` for the type of
the default before it is lowered. For a method call that lookup reads
`struct_method_syms` under the bare `{Owner}::{method}`. Call lowering uses
`{module.Owner}::{method}`, the only row a method gets when its `impl` is in
neither the consumer nor the type's own module. The lookup answered "unknown", the
default counted as non-optional, and the record owner check rejected it.

| shape | before |
|---|---|
| `impl` in the type's module or the consumer | builds |
| `impl` in a third module, default bound to a `val` first | builds |
| `impl` in a third module, `a.m(x) ?? a.n(x)` | rejected |

## Fix

When the first lookup has no answer, `owner_row_method_return_type_v1` reads the
declared return type through the same row as call lowering. An ambiguous row stays
unknown. The owner check is unchanged: a default of another record type is still
rejected.

Spec: `test/01_unit/compiler/mir/third_module_method_coalesce_default_spec.spl`
(2 of 4 before, 4 of 4 after; runs on every host).

Native check, compiler built from release `d4989f442ae` plus this fix: the
rejected programs build and print the right values; a default of another record
type is still refused. `69f30299a8e` types locals bound to such a call in HIR and
does not cover this shape (the spec stays 2 of 4 on `a0dbd270c15` without the fix).

## Still open

Tracked since 2026-12-24 as `mir_null_coalesce_parenthesised_default_refused_2026-12-24`:

`a ?? (b ?? c)` with optional records is rejected with the same message, also in
one file: the lookup has no answer for a nested `??`. Write `a ?? b ?? c`.


`enum_match_expr_type` keeps the bare-row lookup, so its other callers can still
miss the type of such a call. Changing it alters typing for every method call
across `impl` files, so it needs its own change and gate run.
