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

## Cause, traced and reproduced (2026-12-24, Linux aarch64)

The cause inferred above is right, it is general, and the rule behind it is deliberate.

Five-line module `meter.spl`, no `std.spec`:

```
pub trait Meter:
    fn doubled() -> i64
impl Meter for i64:
    fn doubled() -> i64:
        self * 2
pub fn make(value: i64) -> i64:
    value
```

`main.spl` has `use .meter.{make}` and calls `make(21).doubled()`.

| Lane | Result |
|---|---|
| Rust seed, `run` (58,280,120 bytes, 2026-12-16) | prints `doubled 42` |
| Stage 2 of source ba443066623 (not admitted, sha256 44772f507562), `native-build --entry-closure --backend llvm` | `MIR lowering error: unresolved method call: doubled route=runtime-fallback key=::doubled` |
| Self-hosted interpreter | not measured |

One build was made, with the failing form only. The form that imports the trait was not built here.

By reading:

1. HIR (`src/compiler/35.semantics/resolve.spl:253`) registers only the `impl` blocks of the
   module it resolves. The call on `i64` leaves HIR unresolved, whatever is imported.
2. MIR tries again in `try_lower_scalar_trait_method_v1` (`method_calls_literals.spl:7855`), with
   the traits of `mir_visible_scalar_traits_v1` (`provider_metadata.spl:1418`). That function walks
   the names bound in the importing module, so a trait that is not imported is not a candidate.
3. This is on purpose. The comment at the registration says "Only a trait bound in this consumer's
   scope can supply scalar extension methods", `test/fixtures/compiler/scalar_trait_call_receiver/`
   has `hidden.spl` for a same-name trait that must not win, and
   `primitive_receiver_trait_impl_dispatch_2026-08-07.md` (P1-1) hides unimported sibling traits.

The seed accepts the call because it does not ask for the import. For real specs the seed says
nothing: its runner uses built-in matchers.

No text about trait imports was found in `.claude/rules/language.md`, `doc/07_guide` or
`doc/04_architecture`. The rule exists only in the compiler source and its fixtures.

## Which specs are affected

Not the specs that go through the native route of the test runner:
`src/app/test_runner/common/native_framework_wrapper.spl:334` adds
`use std.spec.{ExpectScalarMatcher as ...}` to every generated entry, and
`native_framework_wrapper_spec.spl` pins that for exactly this import line. A spec given directly
to `native-build` does not get that line, and there `use std.spec.*` is needed today. This is from
reading; the native route of the runner was not run here.

A second case is on record: `native_sspec_cuda_inline_lambda_2026-12-01.md`, a spec with the named
form built without the wrapper, with the same two errors. No recorded native pass of a named-form
spec without the wrapper was found.

Counts by text search in `test/`: 6,858 files with `use std.spec.{...}`, 6,419 of them with a
matcher call (review of PR #20517), 3,905 with exactly the line above.

## Open decision (not taken)

- **A. The import is required.** Write the rule in the language docs, make the error name the
  trait and its module, and make the seed ask for it too. Direct `native-build` of a named-form
  spec keeps failing, with a useful message, unless `std.spec` gets a special case.
- **B. Importing a function brings the trait impls of its module on builtin types.** The named
  form then works everywhere. The visibility rule in point 3 has to change, and two modules
  can then make a method on `i64` ambiguous without naming a trait.

Until this is decided the change in PR #20517 is a workaround.
