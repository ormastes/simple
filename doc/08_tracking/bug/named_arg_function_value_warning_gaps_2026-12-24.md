# W-NAMED-ARG-FUNCTION-VALUE misses a module-level lambda and a function held in a field

Status: CLOSED (2026-12-27)

Decision 35: argument names in a call of a function value are refused, with the counted warning W-NAMED-ARG-FUNCTION-VALUE first (27baa31e2cb). Two callees get no warning and stay bound by position, silently: (1) a module-level val gf = \a, b: ... called as gf(b: 1, a: 2); the warning looks at locals and parameters only; (2) a function held in a field, h.f(b: 1, a: 2). Both must be covered before the warning becomes the refusal, or the refusal leaves them as silent swaps. An element of a list called with names is in the same class.

## Evidence

2026-12-24: review 129 of 27baa31e2cb (review129.md). Main row: lambda_call_ignores_argument_names_2026-12-24.

2026-12-24 (w13 lane B): fixed in source. A module-level value (`SymbolKind.Const`), a function-typed field (`h.f(...)`, rewritten to `Call(Field)` in the MethodCall arm, which now calls the warning) and a list element (`fs[0](...)`, an `Index` callee) are now reported. Declared methods/functions are not. Test: `test/01_unit/compiler/backend/interpreter_named_call_arguments_spec.spl`. Stays open until a rebuilt release binary confirms.
