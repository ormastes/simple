# An imported `spawn` function is called as the language `spawn` builtin under `run`

- **Id:** imported_spawn_binds_language_builtin_in_run_2026-12-01
- **Severity:** P2. A library function named `spawn`, imported by name, is
  silently replaced by the language-level spawn builtin. The caller gets an
  `i64` handle instead of the function's declared return type.
- **Status:** wait-verify (P2) — fixed exports in `src/lib/nogc_async_mut/actor/spawn.spl` and guarded `BUILTIN_SPAWN`/`BUILTIN_JOIN`/`BUILTIN_REPLY` with `!has_user_binding` in `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`. Rust unit tests (`cargo test -p simple-compiler --lib callable_assert`: 4 passed) and SSpec specs (`imported_spawn_visibility_spec.spl` 1/1 PASS, `imported_spawn_run_prevention_spec.spl` 2/2 PASS, seed interpreter) pass; awaiting rebuilt seed/Stage-4 binary to re-verify compiled `simple run`. Previously worked around in
  `src/lib/nogc_async_mut/process_set/manager.spl`, which calls
  `spawn_on(get_scheduler(), handlers)` instead of `spawn(handlers)`.
- **Observed:** 2026-12-01, Rust seed `f43f68c218e`, `simple run`, on
  `release/1.0.0` + async unify R4.

## Repro

```simple
use std.nogc_async_mut.actor.{HandlerTable, spawn, get_scheduler}

fn main():
    var handlers = HandlerTable.new()
    val r = spawn(handlers)          # declared -> ActorRef
    print r.send("m", [])            # Runtime error: Function 'i64.send' not found
main()
```

Under `simple test`, the same call in a spec resolves to the imported
`std.nogc_async_mut.actor.spawn.spawn` and returns an `ActorRef`. A library
module (`process_set/manager.spl`) making that call under `test` also did not
dispatch the message; the handler never ran.

## Expected

An imported name shadows the builtin, as for any other imported function. The
compiler's MIR and safety passes already key on the callee *name* `spawn` /
`spawn_actor` (`switch_operators_calls.spl` `call_has_thread_transfer_boundary`,
`safety_checker_transfer.spl`), so resolution must use the bound declaration,
not the spelling.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/lib/nogc_async_mut/actor/imported_spawn_visibility_spec.spl`: `1/1 PASS` (interpreter mode, ARM64).
- `test/01_unit/lib/nogc_async_mut/actor/imported_spawn_run_prevention_spec.spl`: `2/2 PASS` (interpreter mode, ARM64).
- `bin/local/simple run` repro on prebuilt Rust seed: still reproduces `Runtime error: Function 'i64.ask_sync' not found` (exit 132), confirming the prebuilt seed predates the `calls.rs` fix.
- Disposition: `wait-verify` (gated on rebuilt seed / Stage-4 `simple run` verification).
