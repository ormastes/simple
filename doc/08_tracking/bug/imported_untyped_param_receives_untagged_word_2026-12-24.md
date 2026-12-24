# An unannotated or `any` parameter of an imported function receives an untagged word

- Status: CLOSED (fixed) 2026-12-24: the program below is right on macOS arm64 with the admitted Stage 2 `26ae7c85553b` (source `afe3fab680b`), and 348 of 348 further uses match the interpreter
- Severity: P1 (wrong values, no message)
- Found: 2026-12-23, macOS arm64, release/1.0.0 `2f27e95dcbb`. Not platform specific.

## Symptom

Natively compiled, `f` in another module than its caller:

```
fn f(value):            print "{value}"     # f(7) prints <value:0x7>, f("abc") a heap address
fn f(value) -> i64:     value               # f(3) gives 0
fn f(value: any):       print "{value}"     # wrong as well
fn f(value: any) -> T:  print "{value}"     # right: the only right form
```

The same functions in one file are right. The interpreter is right everywhere.
`std.spec`'s `expect(value)` is such a function: natively built specs reported
raw numbers instead of the values they compared.

## Cause

The callee reads its parameter as a tagged word. The caller tags the argument
only when it sees the parameter's type, and the imported signature lost it:

1. an unannotated parameter made the whole signature unknown;
2. a written `any` was diagnosed again in the importer. The new entry in `errors`
   looked like a failed lowering, and the parameter record was dropped.

## Fix

- `module_callable_types.spl`: an unannotated parameter without a default is
  `any`, as `lower_param` has it, and the importer no longer diagnoses a written
  `any`.
- A function whose single statement calls its own unannotated parameter
  (`fn apply(f, x): f(x)`) stays unknown: the declaring module gives `f` a
  function type. The import surface carries that as `calls_unannotated_param_v1`,
  and the surface digest covers it.
- With the argument tagged, every place that takes a scalar has to decode it. The
  landed work on elements of a `list` (`native_list_element_untagged_twice_2026-12-23`)
  does that for any marked `any` word, so nothing is added here.
- A named argument beside an `any` parameter was refused in every method call. It
  is now refused only when the names were not bound to parameters.
- A field declared `any` held whatever word was stored: a typed value raw, an
  untyped one tagged, and readers took it for raw. With arguments tagged,
  `A(a: n).a` read as `i64` would have become 40 for 5. The field now always
  holds the tagged word, as a bare `T` field does: numbers, bools and texts are
  tagged on store, a read is marked, and `h.a -= 1` combines from the tags.
  The declared default of such a field is tagged as well, and a field passed to a
  `mut` number parameter is decoded before the call and tagged again after it.
- `calls_unannotated_param_v1` is read from a function body, and two forms of an
  imported module have none. The body-blanked parse text
  (`module_surface_skeleton_v1.spl`) now keeps such a body. The interface summary
  (`tldr_summary_v1.spl`) records a `calls-bare-param` fallback row, so importers
  read the source. 12 of 21,788 modules under `src` match (3 really call the parameter).
- A method with an unannotated parameter published no parameter types at all, so
  its callers were wrong within one file too. `lower_impl` now records the
  lowered parameter types on the method symbol, and MIR carries them along when
  it copies a provider's method. `expect(x).to_equal(y)` is such a call: natively
  built specs printed `Expected <value:0x1>, got true`.

## Specs

- `test/01_unit/compiler/hir/imported_declared_param_metadata_spec.spl`
- `test/01_unit/compiler/mir/untyped_method_param_tagging_spec.spl`
- `test/01_unit/compiler/driver/module_surface_skeleton_v1_spec.spl`
- `test/01_unit/compiler/driver/tldr_summary_spec.spl`

## Not fixed here

- `E.N(v: value)` with an `any` value and a scalar payload is refused with
  `enum construction ...`.
- `val r = f(x)` through an unannotated `f` in a body of several statements is
  refused with `dynamic callable requires proven arity before indirect emission`.
- A method injected from a trait's default body still gets the raw word
  (`<value:0x7>`), and an imported `x |> f`, `(f)(x)` or `(f(x))` on an
  unannotated `f` gives 1. Both as before this change.

## Measured (macOS arm64, native, 2026-12-24)

116 uses of an untyped parameter from another module, checked against the
interpreter: all right alone, beside an `i64` and beside a class parameter. Three
more do not build, before and after: two slices with an untyped bound (refused on
purpose) and a method called on an untyped value.
