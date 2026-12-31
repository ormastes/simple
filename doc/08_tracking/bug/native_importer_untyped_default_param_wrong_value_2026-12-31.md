# An importer gets a wrong value from a function with an untyped default

Status: open 2026-12-31, P1: a wrong value without an error. #22698 repairs most forms; the
ones below stay wrong. Compiled natively with the compiler sources run by the seed, on Linux
x86_64. The seed interpreter is right.

```
# own.spl
pub fn name(s = "a" + "b") -> text: s
# main.spl
use own.{name}
fn main(): print(name())      # wanted ab, release prints an address
```

The parameter has no written type and the function does not return `i64`. The importer does
not know the type that the owner gives the parameter, so it reads the result as `i64`.

First seen on adbaa759039, Windows x86_64, and repaired by #22698:

| in `own` | call in `app` | wanted | printed on release |
|---|---|---|---|
| `pub fn h(s = 2 as f64) -> f64: s + 1.0` | `h()`, `h(3.5)` | 3.0, 4.5 | 0, 0 |
| `pub fn g(on = not true) -> text: if on: "true" else: "false"` | `g()`, `g(true)` | false, true | two addresses |

In that first run `n = 10u8` was right from an importer. An earlier version of this record said
that `n = K` with `K = 10` gives 81, which was a mistake of the test helper.

## Still wrong, on release and with #22698

`k` is declared as `pub fn k(n = <default>) -> text: "<{n}>"` in `own`. The importer reads the
result of every call wrong, also when an argument is passed.

| default | `k()` in `app` | `k()` in `own` | what to write instead |
|---|---|---|---|
| method call: `[1, 2].len()`, `"a".upper()` | a number, no error | right | the parameter's type: `n: i64`, `n: text` |
| call of `fn f(a: i64): a` or `fn f(a): a` | a number, no error | right | the result type of `f`: `fn f(a: i64) -> i64` |
| call of `fn f(): "x"` | the build stops: clang refuses the emitted file | same build | the result type: `fn f() -> text` |
| a constant that `own` imports: `use own2.{K}`, `n = K`, `K = 10u8` | a number, no error | right | not run |
| the same with `K = 1.5`, result `f64` | 0, no error | right | not run |

For the call of `fn f(a): a` the parameter's type is not enough: with `n: i64 = f(4)` the importer
prints 32 for 4.

A tuple with a suffix, a cast or from a constant is wrong in its own module too:
`native_default_tuple_suffix_or_constant_wrong_number_2026-12-31`.

## Results of #22698

Three groups of programs, release against the branch:

| programs | branch, release | repaired | right on both | wrong on both | broken |
|---|---|---|---|---|---|
| 101 | 0379dabfb85, 0c83b72f63b | 64 | 33 | 4 | 0 |
| 18, what to write instead | 0379dabfb85, 0c83b72f63b | 4 | 5 | 9 | 0 |
| 17 of the review | d427919f4a5, 01613b83544 | 8 | 5 | 4 | 0 |

The artifacts of run 52939694917 (the 101 programs) mark 63 as repaired and 5 as wrong on both.
The fifth, "mixed numbers", counts as repaired here: the branch prints `[1.0, 2.5]` like the
interpreter, and the expected value in the program was the faulty one.

Of the last 4, two are the imported constants above. The other two pass `[1.5]` to
`b = [1, 2]`: the owner's module refuses that on both sides (E1003). An importer printed a
number for it on release and gets the same E1003 with the branch.

Spec: `test/01_unit/compiler/50.mir/importer_untyped_value_spec.spl`, 0 of 5 on release
0c83b72f63b, 5 of 5 on d427919f4a5 (Linux and Windows x86_64).
