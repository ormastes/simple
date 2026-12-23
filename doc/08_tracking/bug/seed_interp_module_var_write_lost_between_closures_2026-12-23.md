# Seed interpreter: a module var write is lost between two closures

Status: CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md).

```simple
var counter = 0
var hooks: [fn()] = []

fn add_hook(body: fn()):
    hooks.push(body)

fn two(body: fn()):
    hooks[0]()
    body()

fn main():
    add_hook:
        counter = counter + 10
    two:
        counter = counter + 1
    print "{counter}"
```

Expected 11. Measured on 2026-12-23 (linux_aarch64, seed `471f3e4839dc`,
rc.78): the seed with `SIMPLE_EXECUTION_MODE=interpreter` gives 1. The seed JIT,
rc.78 `run` and rc.78 native give 11.

The write is kept when the closure calls a function that writes the variable,
when two closures are called from two separate calls, and for `push` on a module
array. A spec file, which has no `fn main`, is right as well: `before_each`, `it`
and `after_each` add up to 1021 there. The cause was not looked for.

Found while measuring
`colon_block_write_to_enclosing_local_differs_by_lane_2026-12-23.md`.

## Resolution (2026-12-23, source fix pending rebuilt seed deployment)

Root cause: colon blocks (`add_hook: ...`, `two: ...`) parse as
`Expr::Lambda { capture_all: false, params: [], body: Expr::DoBlock(nodes) }`
and capture via `CowEnv::project_preserving_bindings` in
`src/compiler_rust/compiler/src/value.rs`. `project_preserving_bindings` copied
module globals from `self.iter()` into `env.overlay` and `env.nonlocal_overlay`
without inserting them into `env.refreshed_globals`. Because
`CowEnv::publish_candidate_entries()` walks `dirty_names ∪ refreshed_globals`,
`refresh_live_bound_globals` in `exec_lambda_impl` saw an empty candidate set
and never refreshed the stale capture-time `counter = 0` in `local_env.overlay`;
identifier lookup then returned the stale overlay value, so the second closure
computed `0 + 1 = 1` and overwrote `10` with `1`.

Fix: in `CowEnv::project_preserving_bindings` (`src/compiler_rust/compiler/src/value.rs`),
insert every projected non-local overlay entry that is already refreshed or has
a global binding (`env.global_binding(name).is_some()`) into
`env.refreshed_globals`, restoring the `publish_candidate_entries()` invariant
without causing read-only closures to re-publish stale values, and check
`self.global_binding(name)` instead of `env.global_binding(name)`. In
`Expr::Lambda` capture (`src/compiler_rust/compiler/src/interpreter/expr/control.rs`),
call `publish_before_block_clone(env)` before capture so builtin higher-order
methods (`filter`/`map`/etc.) that skip `publish_and_repoint` still see dirty
module globals written in the enclosing frame. Also mirror `exec_lambda_impl`'s
live-bound global sync (including `env.release_scope()`, `mark_nodes_locals`,
and `ArmReturn`) around `Value::BlockClosure` in
`src/compiler_rust/compiler/src/interpreter_call/mod.rs`. Regression tests live
in `src/compiler_rust/compiler/tests/interpreter_block_closure_globals_test.rs`.
The status was `open` until a seed with the repair was built.
