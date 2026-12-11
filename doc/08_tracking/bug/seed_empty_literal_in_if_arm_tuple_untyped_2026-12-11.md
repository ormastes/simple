# Seed: empty `[]` in an if-arm tuple defaults to `[i32]`

- **Date:** 2026-12-11
- **Status:** open (Rust seed only; the pure-Simple compiler is not known to share it)
- **Found by:** PR #15946 (Stage 2 blocker E1003 at `src/app/cli/native_build_worker_entry.spl:158`)

## Repro

```
val runner: fn(Task) -> (i64, [text], text) = \t:
    if t.paths.len() > 0:
        (1, [], "failed")
    else:
        (0, t.paths, "")
run_loop(runner)
```

The untyped `[]` gets the default element type `i32`, the if-join keeps the first
arm, so the lambda result is `(i64, [i32], text)` and the argument check reports
E1003 against the declared `(i64, [text], text)`. The empty literal is not typed
from the other arm or from the expected result type.

## Workaround

Bind the literal to a typed local first: `val no_modules: [text] = []` and use
`no_modules` in the tuple (applied in `task_runner`).

## Tests

`fn_arg_mismatch_names_the_differing_result_position` pins the premise with
`expect_err`: when it starts lowering, delete it and close this bug.
`fn_arg_with_typed_empty_array_is_accepted` covers the workaround.
Related: `typed_empty_array_constructor_rejected_2026-08-10.md`.
