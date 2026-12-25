# An untyped module lambda is refused for a parameter `fn(T) -> T`

**Status:** open (P2)

```simple
fn ag<T>(f: fn(T) -> T, v: T) -> T: f(v)
val UP = \s: s + "!"
fn main():
    print ag(UP, "x")
```

Expected: `x!`. The native build refuses the program: "the function type of the module lambda `UP` is not known where it is
used: write the type, ...".

| Program | Release 865e737ea64 | 62e0adfe2c3 | Now |
|---|---|---|---|
| `ag(UP, "x")`, `\s: s + "!"` | prints a number and `!` | refused | refused |
| `ag(UP, 4)`, `\s: s + 1` | prints `<value:0x21>` | refused | refused |
| `val R: text = ag(UP, "x")` in the module | prints a number | refused | refused |

A local `val g = \s: ..` gets `T` from the other arguments (`settle_passed_lambdas_v1` in
`lambda_variable_signature.spl`). A module value has no such pass: its uses stand in many functions, and they can disagree.

Writing the type does not help yet when the program calls such a generic function: `val UP: fn(text) -> text` ends in the clang
error of `native_module_function_value_direct_call_does_not_build_2026-12-25`, on release as well. A local lambda works.
