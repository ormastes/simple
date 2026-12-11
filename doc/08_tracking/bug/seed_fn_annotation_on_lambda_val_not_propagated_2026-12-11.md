# Seed: `val x: fn(..) -> T = \..` annotation does not reach the lambda body

- **Date:** 2026-12-11
- **Status:** open (Rust seed only)
- **Found by:** PR #15946

## Repro

```
val runner: fn(Task) -> (i64, [text], text) = \t:
    (1, [], "x")
```

The declared result type `(i64, [text], text)` is not used as the expected type
while inferring the lambda body, so body expressions that need context (the empty
literal here, see `seed_empty_literal_in_if_arm_tuple_untyped_2026-12-11.md`)
fall back to defaults and the later signature check fails with E1003.

## Workaround

Give every context-dependent expression in the lambda body an explicit type
(typed local), as done in `task_runner`.

## Not the same as

`hir_lambda_param_hint_outlives_module_scope_2026-11-14.md`: that is a stale
parameter hint across modules; this is the missing expected-result flow.

## Tests

Same pinned test as the empty-literal bug.
