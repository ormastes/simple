# A spec with a named std.spec import does not build natively

- Status: open

`use std.spec.{describe, it, expect}` works in the interpreter. With `native-build` the
same file stops with:

```
MIR lowering error: unresolved method call: to_equal route=runtime-fallback key=::to_equal
MIR lowering error: cannot materialize lambda for its declared function slot
```

## Evidence (macOS arm64, Stage 2 09263e3b177b, source c7dc73457f7)

`nil_optional_aggregate_copy_macos_spec.spl` and
`zerokind_nil_optional_aggregate_invariant_spec.spl` failed with both errors. Changing only
the import to `use std.spec.*` made them build and pass, 3/3 and 4/4 (PR #20517).

`expect` returns `i64` and `to_equal` comes from the trait `ExpectScalarMatcher`, which the
named import does not bring in. That this is the reason is inferred from the source and the
import change, not traced in the compiler.

## Scope

3905 files under `test/` have exactly this import line. Only the two above were built, so how
many fail is not known. Expected to be the same on every platform; only macOS was checked.

## Next step

Either let the named import of `expect` bring its matcher trait into scope, or make the error
name the missing trait. Do not rewrite 3905 files by hand.
