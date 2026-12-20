# Pure parser confirms `a < xs[i] > (c)` as a generic call

**Status:** CLOSED (P3) ? Implementation commit `f9122d8687b` records a fix to reject explicit type arguments on a value and reports `explicit_type_args_on_value_spec.spl` 7/7. This projects the existing tracker disposition; no additional native qualification is asserted here.
## Open 2026-12-11 (P3), found in Fable review of #15977

`try_skip_ident_generic_args` (`src/compiler/10.frontend/core/parser_expr.spl`)
treats `[` as continuing a type argument. So `a < xs[i] > (c)` and
`x.m(a < Tab[i], b > (c))` scan as `<xs[i]>(`, are confirmed as a generic call,
and are reparsed with `parser_parse_type`. That reads `Tab[i]` as a legacy `[T]`
application and warns `Tab<...> instead of Tab[...]`. The Rust seed rejects
this source outright.

**Historical limitation before the fix:** the scanner cannot tell this apart from the real legacy call
`foo<List[i64]>(x)`, where the warning is correct. A fix changes what parses:
either reject it, as the seed does, or parse it as comparisons. That needs a
parity decision.

Repro: `parse_module_silent("fn f(a: i64, xs: [i64], i: i64, c: i64) -> bool:\n    a < xs[i] > (c)\n", "r.spl")`,
then `parser_warnings_get()` holds one `type parameters` deprecation.
