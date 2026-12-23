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

The payload of an `Optional(Any)` is written as a decoded integer (`lower_array_first_or_last` decodes with the MIR type of
`Any`, i64) and read back as `Any`. A consumer cannot know if the word is tagged. The `??` lowering keeps i64 for its result.
`xs[i] ?? default` of #19898 uses the declared element type, and `Any` declares none, so it does not cover these.

`test/01_unit/compiler/mir/list_any_get_scalar_sink_unwrap_spec.spl`, case "decodes an if-val binder on a list get exactly
once", is red on release for this reason (2 decodes instead of 1).

Repair: keep the tagged word as the payload, as for a bare `T` (`elem_is_type_param`), and let the readers of an optional
payload (`??`, `!`, `.unwrap()`, `if val`, `Some(x)`, `.unwrap_or()`) hand it on tagged and typed `Any`.
