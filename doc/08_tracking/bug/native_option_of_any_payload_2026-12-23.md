# Native: the payload of an optional element of a `list` has no fixed form

**Status:** OPEN (P1)
**Date:** 2026-12-23

`d: list` with `d.first()`, `d.last()`, `d.get(i)`, and `u.get(k)` on a dict of `list` elements. Silent wrong values.
Measured on release 60129293dd4 through its lowering, clang and the C runtime.

| Program | Native | Interpreter |
| --- | --- | --- |
| `d.first() ?? "n"` on `["ab", "cd"]` | an address | ab |
| `d.last()!`, `d.first().unwrap()` on the same list | an address | cd, ab |
| `if val x = d.first(): x + 1` on `[200, 8]` | 26 | 201 |
| `match d.get(1): case Some(x): x + 1` on `[200, 8]` | 2 | 9 |
| `d.first() ?? 0.5` on `[1.5, 2.5]` | an address | 1.5 |
| `d.get(7) ?? 0.5` | 0 | 0.5 |
| `u.get("z") ?? "none"`, `u = {"a": d[0], "b": d[1]}` | an address | none |

`d.first() ?? 1` and `d.last()! + 1` on integers are right.

Measured again on release aa1432a187d, which has #19898 and #19951: `d.first() ?? "n"`, `u.get("a") ?? "n"` and
`u.get("z") ?? "none"` are right as the result of a function that returns `text`. Inside a text, `"{d.first() ?? x}"` still prints an
address, and `if val x = d.first(): x + 1` is still 26.

A plain use of the binder was right on release: `if val x = d.first(): x`, `return -x`, `match x`, `0..x`. Only the operators, `{x}` and
the tuple and text forms above were wrong. A change that gives the binder another form has to keep the plain uses.

The payload of an `Optional(Any)` was written as a decoded integer (`lower_array_first_or_last` decoded with the MIR type of
`Any`, i64) and read back as `Any`. A consumer could not know if the word was tagged. The `??` lowering kept i64 for its result.
`xs[i] ?? default` of #19898 uses the declared element type, and `Any` declares none, so it does not cover these.

`test/01_unit/compiler/mir/list_any_get_scalar_sink_unwrap_spec.spl`, case "decodes an if-val binder on a list get exactly
once", is red on release for this reason (2 decodes instead of 1).

## Repair on `work/rel100-list-any-land-c21f`

The payload is always the tagged word, whoever builds the option: `first`, `last`, `get`, `at`, `pop`, `get` of a dict of `list` elements,
`Some(d[0])`. The readers (`??`, `!`, `.unwrap()`, `.unwrap_or()`, `if val`, `Some(x)`, `.map`) hand it on tagged and typed `Any`; the
place with a declared type decodes it. `"{x}"` of such an option prints the value or `nil`. `Some(d[0])` into `i64?`, `text?`, `f64?`, `bool?` and a struct option stores the form of the slot.
Fixture `list_options` in `list_element_native_options_spec` (every way to build one, every way to read one, five element types).

Not covered, the same on release: `val x = d.pop(); x + 5`, see `native_operator_on_popped_option_uses_handle_2026-12-24`. `[nil, 2].first().is_some()` is true; the seed interpreter gives false, the self-hosted one true.

763 generated programs (every way to build such an option with every way to read it) through lowering, clang and the C runtime against
the interpreter: release 2f27e95dcbb 387 right, the branch 726, none right on release and wrong on the branch. Of the other 37 most
have no reference: the interpreter refuses `.map` on an option, prints `Option::Some(200)` for `"{Some(d[0])}"` where the owner's
decision of 2026-12-05 asks for 200, or the program does not parse. Kept open until a rebuilt Stage 2 is measured.
