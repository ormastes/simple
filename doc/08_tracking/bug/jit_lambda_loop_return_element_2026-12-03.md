# Seed JIT: a `for` loop in a lambda that returns an element gives the wrong value

- **Filed:** 2026-12-03
- **Severity:** P1 (wrong value, exit 0)
- **Status:** OPEN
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

## Test

None committed. A parity case belongs in
`src/compiler_rust/driver/tests/jit_error_paths_parity.rs` with the fix; it is
not added as an `#[ignore]` test, because CLAUDE.md does not allow skipped
failing tests without approval. Expected stdout for the four-call form:
`1\n2\n3\n0\n`.
