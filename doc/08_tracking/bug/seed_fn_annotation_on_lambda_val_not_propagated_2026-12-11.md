# Seed: `val x: fn(..) -> T = \..` annotation does not reach the lambda body

- **Date:** 2026-12-11
- **Status:** fixed (verified 2026-12-11, seed binary built from current release/1.0.0 tree)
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

## Verification 2026-12-11 (fixed)

Reproduced against the seed binary built from the current `release/1.0.0`
tree (`src/compiler_rust/target/bootstrap/simple`, Linux x86-64):

- **Positive control** — the exact `empty_ok` case from the pinned test
  (`val runner: fn(Task) -> (i64, [text], text) = \t` with a
  `(1, [], "failed")` if-arm): compiles with exit 0 and no E1003. The
  declared result type now reaches the lambda body expected type.
- **Negative control** — the same shape with `[1i32]` in the tuple arm:
  fails with exit 1 and `error[E1003] ... (result differs: (i64, [text],
  text) vs (i64, [i32], text))`, naming the differing result position.
  The check is live, not vacuous.

Executable evidence (both run with `SIMPLE_SEED_CLOSURE_BIN` pointing at
the seed binary):

- Reproducer: `test/01_unit/compiler/hir/seed_fn_annotation_lambda_val_result_spec.spl` — 1/1 PASS.
- Prevention: `test/01_unit/compiler/hir/seed_fn_annotation_lambda_val_result_prevention_spec.spl` — 2/2 PASS (typed empty-array local accepted; `[i32]` arm rejected with E1003 naming the differing position).

Note: when the spec runner's cwd is not the repo root the seed-presence
guard skips these specs (same behavior as the pre-existing
`seed_named_fn_array_literal_result_spec.spl`); they pass when
`SIMPLE_SEED_CLOSURE_BIN` is set or the runner cwd is the repo root.
