# A closure reads a generic struct field as the erased template's type

- **Status:** VERIFICATION PENDING (P2; fixed in source at `fd9b84d09f0`; spec 4/4 PASS on macOS arm64 and Linux aarch64; native check passed on macOS arm64 only)
- **Severity:** P2
- **Component:** `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`

## Symptom

```
MIR lowering error: field 'size' on erased generic value 'T': no record identity could be inferred at this call site
```

With `struct Lookup<T>: value: T?`, the expression `find(7).unwrap().value?.size`
compiles in a function body and is refused inside a closure or a trailing block.
The enclosing closures then also fail with "cannot materialize lambda for its
declared function slot". Every SSpec `describe`/`it` body is a closure, so this
stopped `summary_store_byte_paging_spec.spl` from building natively.

## Cause

A closure body is lowered by a new `MirLowering` that receives copies of the
enclosing one's tables. `struct_field_type_param` and
`struct_field_over_type_param` were copied only when a declaration repository is
present. Without one, the closure did not know that `value: T?` depends on `T`,
so the instance's `Stat?` was never substituted.

## Fix

Copy both tables unconditionally, next to `struct_type_param_names`.

## Evidence (2026-12-23, macOS arm64)

- `test/01_unit/compiler/50.mir/closure_generic_field_instance_type_spec.spl`:
  2 of 4 without the fix, 4 of 4 with it. One case checks that a field the
  instance does not have is still refused.
- Native: a compiler built with the fix compiles closure reads of `T` and `T?`
  fields (i64, bool, f64, text, struct, `[T]` element) and prints the same values
  as the interpreter. The previous Stage 2 refuses the `T?` program.
- Not run on Linux, Windows or BSD. The change has no platform-specific code.
