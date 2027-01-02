# Seed: argument names in a call of a function value are ignored or half-read

**Status:** fixed. **Found:** 2026-12-31, tests for the defaults of lambdas. **Fixed:** 2027-01-02 (`2db6bd1cbbf56bb90bae5b4eff4760066bde97be`).

```simple
fn main():
    val f = \x, y: x * 10 + y
    print f(y: 5, x: 1)    # interpreter 15, default mode and JIT 51
    print f(q: 5, x: 1)    # interpreter 10, default mode and JIT 51; no such name
```

Nothing is reported. The JIT binds by position. The interpreter binds by the
names of the value that arrives, so the result of a call through a parameter
depends on the caller, and an unknown name leaves the parameter without a value.

The JIT is wrong for a lambda, a `fn(..)` literal, an alias of a declared `fn`,
a callback parameter, a field and a list element. A nested `fn` called by its
own name, and a declared function or method, are bound by name and are correct.

Expected (decision 35): refused at compile time in every mode, as the
self-hosted compiler does with `[E-NAMED-ARG-FUNCTION-VALUE]`
(`src/compiler/20.hir/hir_lowering/_Expressions/call_arity.spl`). The type of a
function value carries no parameter names. A nested `fn` stays allowed.

Main row: `lambda_call_ignores_argument_names_2026-12-24` (self-hosted, closed).
