# Seed JIT: a `for` loop in a lambda that returns an element gives the wrong value

- **Filed:** 2026-12-03
- **Severity:** P1 (wrong value, exit 0)
- **Status:** FIXED (branch `work/jit-divergences-r2-20261203`)
- **Affects:** seed Cranelift JIT lane (`SIMPLE_EXECUTION_MODE=jit`). The interpreter is right.
- **Not a regression:** the output is identical on the base seed (`origin/release/1.0.0`
  `df8fade8082`, sha256 `276514ec...`) and on the seed of
  `work/jit-safepoint-hoist-20261203` (sha256 `ce8f354b...`).
- **Found by:** the follow-up lane of
  `doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`.

## Minimal repro

```simple
fn main():
    val xs = [1, 2, 3]
    val f = \k:
        for x in xs:
            if x > k:
                return x
        0
    print f(1)
```

| engine | output |
|---|---|
| interpreter (`SIMPLE_EXECUTION_MODE=interpret`) | `2` |
| JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`) | `3` |

## Further observations (same two seeds, same flags)

| program | JIT | interpreter |
|---|---|---|
| the repro, `f(0) f(1) f(2) f(5)` | `1 3 3 0` | `1 2 3 0` |
| `xs = [10, 20, 30]`, tail `-1`, `f(15)` | `-1` | `20` |
| `xs = [10, 20, 30, 40, 50]`, tail `0`, `f(15)`, with `print "x={x} k={k}"` first in the body | `x=10 k=15` then `0` | `x=10 k=15`, `x=20 k=15`, `20` |
| the array as a lambda parameter, `\ys, k:`, `f([10, 20, 30, 40, 50], 15)` | `10` | `20` |
| `if x == k: return x * 100`, `f(20)` and `f(30)` | `0 0` | `2000 3000` |

With the `print` probe, the JIT runs the loop body once and then leaves the
lambda when the first test fails, so the loop never reaches its second
element. The value returned is not always the tail value, though: `1 2 3` with
`f(1)` gives 3 and the parameter form gives 10. The cause has not been
traced in the lowering, and these results do not say which element or slot the
returned value comes from.

Correct on the JIT with the same seeds:

- the same body in a named function (`fn first_above(xs: [i64], k: i64)`);
- the same lambda with a `while` loop and an index (`return xs[i]`);
- a lambda inside a function whose `while` loop reads the function's captured
  array parameter.

So it takes a lambda and a `for .. in` loop with a `return` inside it.

## Cause

Not the return edge. HIR numbers a lambda's parameters and body locals after
the enclosing function's locals, then truncates the function's local table
(`lower_lambda`, hir/lower/expr/control.rs), so those indices lie past the
table MIR lowering starts from. The `for` lowering allocates its counter slot
`__for_index_*` at `params.len() + locals.len()` of that table, which was the
index of the loop variable (or a lambda parameter). The element was stored
into the counter: `[1, 2, 3]` with `f(1)` read `x = 1`, the counter became
`1 + 1 = 2`, the next read was `xs[2] = 3`. With `[10, 20, 30]` the counter
became 11 after one element and the loop ended. A lambda without `return` is
affected the same way (`s = s + x * k` over `[1, 2, 3, 4]` gave 4, not 10).
It depends on how many locals the enclosing function has: in a `main` with
more locals declared after the lambda, the indices do not meet, which is why
the same lambdas can be right in one program and wrong in another. Every
other MIR site that allocates a slot at `params.len() + locals.len()` inside a
lambda body had the same exposure.

## Fix

`lower_lambda` (hir/lower/expr/control.rs) no longer truncates the local table
after the body; it restores only the name mapping. Every lambda local keeps a
function-wide index of its own and its declared type, so slots MIR allocates
come after it, and a sibling or nested lambda, or a local declared after the
lambda, never reuses its index.

A first version (a29800607b5) kept the truncation and pre-declared the
lambda's index range in MIR (`locals_end` on the Lambda node). Review found it
broke nested lambdas on a native build: the outer lambda pre-declared the
inner lambda's slots typed `any`, the inner pre-declare then did nothing, and
the binary stopped with "value is not callable" (exit 70). It also left the
index sharing between lambdas in place. Replaced by the HIR change above.

## Test

`for_loop_in_a_lambda_returns_the_matching_element` in
`src/compiler_rust/driver/tests/jit_error_paths_parity.rs`, red before the
fix: the four-call form (`1 2 3 0`), the array as a lambda parameter (`20`),
`return x * 100` (`2000 3000`) and a summing lambda without `return`
(`10 100`), each lambda in its own small function.
`native_nested_lambdas_with_for_loops_keep_their_locals_apart` (native build;
the strict JIT refuses a lambda inside a lambda): an inner lambda reading its
own parameter in a loop, an inner lambda capturing an outer local, two sibling
inner lambdas, a lambda built inside a loop and an `f64` accumulator. Base
printed `4 46 7 24` and stopped. `lambda_locals_keep_their_own_slots` (HIR).
