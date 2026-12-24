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

Decided below. Asked here first: either let the named import of `expect` bring its matcher trait into scope, or make the error
name the missing trait. Do not rewrite 3905 files by hand.

## Cause, traced and reproduced (2026-12-24, Linux aarch64)

The cause inferred above is right, it is general, and the rule behind it is deliberate.

Seven-line module `meter.spl`, no `std.spec`:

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
matcher call (review of PR #20517), 3,904 `.spl` files with exactly the line above (the 3905 at the
top also counts `erp_bridge_spec.spl.pre-erp`).

## The question that was open

- **A.** The trait must be imported for its methods on a builtin type to resolve.
- **B.** Importing a function brings the trait impls of its module on builtin types.

Decided 2026-12-24 by the Fable design review: **A**. Its text follows. Step 1 of the order of work
is done with this change; steps 2 to 5 are open, so this record stays open.

## Decision (2026-12-24): A. A trait method on a builtin type needs the trait imported

**What.** A method that a trait gives to a builtin type (`i64`, `f64`, `bool`, `char`, `text`, unit) resolves only when that trait is bound in the calling module: by name (`use m.{Trait}`), by alias, or by `use m.*`. Importing a function of a module does not bring that module's trait impls. This is what native code does today; it becomes the rule for every lane.

**Why (robust before fast before consistent).**

- Robust. Under B the meaning of `x.doubled()` on an `i64` depends on every module from which the file imports any function. Adding an unrelated import, or a library adding an impl for `i64`, can change which code runs or make a compiling file ambiguous, and the file names no trait that a reader or a tool could look for. Under A a call can only be reached through a name written in the file, and two candidates are an error the user can resolve by choosing an import.
- The tree already decided this once. `test/fixtures/compiler/scalar_trait_call_receiver/hidden.spl` is exactly case B (a function is imported, its module's trait for `i64` must not apply), `ambiguous.spl` pins the two-trait error, and `primitive_receiver_trait_impl_dispatch_2026-08-07` (P1) hides unimported sibling traits. B reverses a pinned P1 repair.
- Private names. A trait with package visibility is not a candidate outside its package (`mir_visible_scalar_traits_v1`). Under B its methods would reach modules that are not allowed to name it. Under A what cannot be named cannot be used.
- Other languages. Rust requires the trait in scope and its error names the trait and the `use` line. Kotlin extension functions, C# extension methods and Scala implicits also need an import. Swift makes extensions visible with the whole module, never with one imported function, and Haskell's global instances are the known source of orphan-instance conflicts. None gives B's rule.
- Cost. No lookup beyond the names already bound; B needs the impl tables of every module a file imports from.
- Consistent comes last and is still met: after the work below all lanes answer the same.

**What breaks.**

- `src/`: nothing expected. The compiler, the library and the apps are already built natively under this rule.
- `test/`: nothing through the test runner. Its native route adds the trait import (`native_framework_wrapper.spl:334`), and the seed runner uses built-in matchers. A spec handed directly to `native-build` with `use std.spec.{describe, it, expect}` keeps failing, now with a message that says what to add. Not measured: other trait methods on builtin receivers in specs that only the seed has run; the warning step below counts them.
- Under B, by contrast: `hidden.spl` and the P1 rule change meaning, and any two imported modules with a same-named method on a builtin type become ambiguous in files that compile today.

**No special case for `std.spec` in the compiler.** The runner's wrapper stays as it is. The spec guide says: a spec that is built directly imports `use std.spec.*` or names `ExpectScalarMatcher`. PR #20517 is then the intended form, not a workaround.

**Diagnostic wording.** One error with its own code (to be assigned), in place of `unresolved method call: doubled route=runtime-fallback key=::doubled`:

```
error: no method `doubled` on `i64` in this module
  note: trait `Meter` of module `meter` gives `i64` a method `doubled`, but `Meter` is not imported here
  help: add `use meter.{Meter}` (or `use meter.*`)
```

- Several traits fit: one `note` per trait, in module-name order, and `help: import the one you mean`; never pick one.
- The trait is not visible from this module (package visibility): `note: trait `Meter` of module `meter` is private to its package`, and no `help` line.
- No trait fits: the plain "no method" error, without a note.
- Two imported traits both fit: the existing ambiguity error, which names both traits.

**What each lane changes.**

- Native (MIR): behaviour stays; only the error text changes. The candidates for the note come from the impls of the modules the file imports from; they are used for the message only, never for resolution.
- Self-hosted interpreter: not measured today. Measure it with the `meter.spl` pair of this record; if it accepts the call, it has to refuse with the same error.
- Rust seed: accepts the call today. First a counted warning with the same text, then the error once `src/` and `test/` are at zero. The seed's built-in spec matchers are unchanged.
- Docs: the rule, with the example and the error, in `.claude/rules/language.md` and the language guide; the import line for directly built specs in the spec guide.

**Order of the work.**

1. Docs and this decision on the record.
2. The native error text, with fixtures: one trait, several traits, a private trait, none. `hidden.spl` and `ambiguous.spl` stay green unchanged.
3. Measure the self-hosted interpreter; align it if it differs.
4. Seed warning; count hits in `src/` and `test/`; add the missing imports.
5. Seed error. Close this row when the `meter.spl` pair gives the same error in all three lanes and the trait-importing form runs in all three.

**Not verified when this was decided.** The self-hosted interpreter's behaviour; the form that imports the trait was not built natively in this record; the number of seed-only call sites that step 4 will find.
