# An untyped default that is a tuple with a suffix, a cast or from a constant is a wrong number

Status: open 2026-12-31, P1: a wrong value without an error. Compiled natively with the
compiler sources run by the seed, on Linux x86_64, release 0c83b72f63b and #22698 (0379dabfb85),
which does not repair it. The seed interpreter is right.

```
pub fn k(n = (10u64, 1.5)) -> text:
    "<{n}>"

fn main():
    print(k())        # wanted <(10, 1.5)>, prints <11748487195806>
```

| default | `k()` in the same module | `k()` in an importer | `k((3u64, 2.5))` in the same module |
|---|---|---|---|
| `n = (10u64, 1.5)` | a number | a number | right |
| `n = (10 as u64, 1.5)` | a number | a number | right |
| `val K = (10u64, 1.5)`, `n = K` | a number | a number | right |
| `val K = (10, 1.5)`, `n = K` | a number | a number | right |
| `n = (10, 1.5)` | right | release a number, #22698 right | right |

On release an importer also reads the result for a passed tuple wrong; with #22698 that is right.

What to write instead, each form run in both modules and right with #22698:

- the parameter's type: `n: (u64, f64) = (10u64, 1.5)`, also with `10 as u64` and with `K`;
- for a constant, its type: `val K: (u64, f64) = (10u64, 1.5)`. On release an importer still
  gets a number with this form; use the parameter's type there.

The cause is not looked for. The parameter gets its type in `lower_param`.
