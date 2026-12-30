# An untyped lambda in a module or script `var` is refused where the `var` is assigned again

**Status:** open (P2)

```simple
fn ap(f: fn(i64) -> i64) -> i64: f(4)
var H = \n: n + 1
fn go() -> i64: ap(H)
print "{go()}"
H = \n: n * 5
print "{go()}"
```

Expected: `5` and `20`. The native build refuses the program: `[E-HIR-LAMBDA-VARIABLE-001] H starts with a lambda and more than
one function is used in its place, ... the type of parameter 1 is not known; write the type`.

| Program | Release 865e737ea64 | Now |
|---|---|---|
| integer lambdas, no written type | `5 20` | refused |
| text lambdas, no written type | a number and `a`, a number and `b` | refused |
| one integer and one text lambda | prints a number | refused |
| integer lambdas, `var H: fn(i64) -> i64` | `5 20` | `5 20` |
| text lambdas, `var UP: fn(text) -> text` | wrong values | `xa xb` |

So the integer program without a written type is a loss against release; the text program is not. Lambda typing settles the type
of a variable from its uses in ONE body (`settle_lambda_variables_v1` in `lambda_variable_signature.spl`). The uses of a
module `var` stand in several functions, so nothing is known about parameter 1.

A module `var UP = \s: s + "v"` that is never assigned again and is passed to a typed parameter is refused too when its body is
text or a float; release prints a wrong value for it. An integer one builds and is right.
