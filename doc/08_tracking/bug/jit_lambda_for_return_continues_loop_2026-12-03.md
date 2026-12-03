# JIT: `return` inside a `for` loop in a lambda does not leave the loop

- **Filed:** 2026-12-03
- **Severity:** P1 (wrong value, exit 0)
- **Status:** OPEN
- **Affects:** seed Cranelift JIT lane. Present on the seed before PR #13970
  (`bcd591c1...`) and on release tip `805b89f0f86`; not caused by the JIT
  error-path or reader changes.
- **Found by:** the follow-up lane of
  `doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`.

## Repro

```simple
fn main():
    val xs = [1, 2, 3]
    val f = \k:
        for x in xs:
            if x > k:
                return x
        0
    print f(0)
    print f(1)
    print f(2)
    print f(5)
```

| engine | output |
|---|---|
| interpreter (`SIMPLE_EXECUTION_MODE=interpret`) | `1 2 3 0` |
| JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`) | `1 3 3 0` |

`f(1)` should return the first element above 1, which is 2. The JIT returns
3, the last element above 1; `f(0)` returns 1. Not checked further: whether
`f(0)` is right because the first element is treated differently or by
another path.

## What narrows it

Same seed, same flags, all correct on the JIT:

- the same body in a named function (`fn first_above(xs: [i64], k: i64)`);
- the same lambda with a `while` loop and an index instead of `for x in xs`;
- a lambda whose `while` loop returns `xs[i]`.

So it takes all three: a lambda, a `for .. in` loop, and a `return` inside
it. The observed values fit a `return` that records its value and lets the
loop run on, so the last match wins; the cause has not been read in the
lowering.

## Test

`driver/tests/jit_error_paths_parity.rs`:
`return_inside_for_loop_in_lambda_leaves_the_loop`, marked `#[ignore]` until
this is fixed. It fails today with JIT stdout `1\n3\n3\n0\n`.
