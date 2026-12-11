# decorator_fn_arm_drops_implicit_return_2026-11-14

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.

- **Severity:** P3. **Status:** resolved (verified 2026-11-26, BF-3).
- **Found by:** `test_private_access_closure_guard_paths_2026-11-14` (decorator fixture).

## Symptom

A named `fn` used as a runtime decorator decorates to nil when it returns its
result by implicit last expression. The decorated name then fails at its call:

```
use app.runner.deco.{apply_dec}       # applies `@dec` to a nested fn, then calls it
fn mk(f: fn() -> i64) -> fn() -> i64:
    val x = 42
    \: x                                # implicit return
print apply_dec(mk)
```

```
error[E1002]: function `inner` not found
```

`return \: x` instead of the implicit form runs and prints `42`. A lambda
decorator (`\f: ...`) is not affected.

Measured on the seed built from `549b28a2777` (before the guard-path fix) and
after it, on both the default lane and `SIMPLE_EXECUTION_MODE=interpret`:
rc 1 with `function inner not found`; with `return`, rc 0 and `42`.

## Cause (suspected)

`call_value_with_args` (`interpreter_eval.rs`) runs a `Value::Function`
decorator with `exec_block` and `control_to_value`, not through
`execute_function_body`. The implicit last-expression value of the body is
lost on that path, so the decorator returns nil and `inner` is rebound to nil.

## Not done here

The fixture in `test_private_access_matrix_spec.spl` uses an explicit `return`
so it tests the visibility rule only. Fixing the return value means routing
the arm through the normal function body path, which is a separate change.

## Verification (2026-11-26, BF-3)

Already resolved in `src/compiler_rust/compiler/src/interpreter_eval.rs` (delegates `Value::Function` calls in `call_value_with_args` through `execute_function_body`, with regression test `test/01_unit/interpreter/decorator_fn_implicit_return_spec.spl` in tree).

- Verified `cargo test -p simple-compiler -j 2 --lib call_value_with_args_function_preserves_implicit_tail_return`: `1 passed; 0 failed; 5059 filtered out`.

## Tip Re-verification (2026-11-29, p3-sweep2o)

- Confirmed closed/stale at tip (`ded8ea49b58`):
  - `cargo test --release -p simple-compiler -j 2 --lib call_value_with_args_function_preserves_implicit_tail_return`: `1 passed; 0 failed; 5213 filtered out`.
  - `SIMPLE_LIB=C:/dev/lanes/p3-wb/src C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/interpreter/decorator_fn_implicit_return_spec.spl`: `2 examples, 0 failures` (`outcome=OK`).
  - `SIMPLE_EXECUTION_MODE=interpret` `@mk` decorator repro: rc 0, prints `42`.
