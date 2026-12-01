# P4 `test` dies with `invalid operands for <=`: the HIR interpreter has no binding for `rt_atomic_int_new`

- **Date:** 2026-12-01
- **Status:** OPEN (P1). The site is located by reducer (measured). The mechanism
  is located by source reading (inferred from code, consistent with every
  measurement).
- **Area:** HIR interpreter extern dispatch (`unregistered_extern_silent_nil` class)
- **Seen in:** the hand-linked diagnostic P4 (`p4-lane-20261130/handlink/final2/rel/simple`,
  sha256 `0a54f2dc…`), built by P3a from frozen `be698e8279c`

## Symptom

`simple test <tiny spec>` on P4 gives `executed=1 passed=0 failed=1`, with
this error:

```
Runtime error in src/app/test_runner_new/test_db_lane_main.spl:
Interpret error in app.test_runner_new.test_db_lane_main: invalid operands for <=
```

`run src/app/test_runner_new/test_db_lane_main.spl` fails the same way with
no arguments, before `main` prints anything. So the failure is in
module-level initialisation, not in the record handling.

## Locating it (measured, P4 `run`)

Each probe file holds one `use` line from the failing module plus
`fn main(): print "ok"`. At each level exactly one import reproduces the
error, and every sibling prints `ok`:

```
test_db_lane_main
 -> std.nogc_sync_mut.test_runner.test_runner_helpers
 -> std.test_runner.test_runner_files
 -> std.test_runner.test_manifest_scanner
 -> std.test_runner.doctest_runner
 -> std.test_runner.test_executor_parsing
 -> std.mcdc.dynamic_probe          (module-level `var` initialisers)
```

The minimal reproducers are top-level initialisers:

| File | Result |
|---|---|
| `use std.nogc_sync_mut.atomic.{AtomicI64, atomic_i64_new}` + `var a: AtomicI64 = atomic_i64_new(0)` | `invalid operands for <=` |
| `use std.nogc_sync_mut.mcdc.probe_registry.{McdcProbeRegistry}` + `var r = McdcProbeRegistry.create(160, 160)` | `invalid operands for <=` (its constructor calls `atomic_i64_new`) |
| `use std.nogc_sync_mut.concurrent.mutex.{Mutex, mutex_new_gate}` + `var m = mutex_new_gate(0)` | `panic: E-SFFI-MUTEX-001: rt_mutex_new returned no handle` (same class) |
| `mcdc_default_policy(...)`, `rt_thread_local_new()`, `MCDC_ASPECT_ABI_V1`, `catalog_new` | `ok` |

`std.mcdc.dynamic_probe` runs both `McdcProbeRegistry.create(160, 160)`
(`lib/nogc_sync_mut/mcdc/dynamic_probe.spl:17`) and
`atomic_i64_new(0)` (`:27`) at module level.

## Mechanism (source reading)

`atomic_i64_new` (`src/lib/nogc_sync_mut/atomic.spl:262-268`) is:

```
handle = rt_atomic_int_new(value)
if handle <= 0: panic(...)
```

The HIR interpreter calls an extern through `call_hir_function`
(`src/compiler/70.backend/backend/interpreter_calls.spl`, the `if fn_.is_extern`
arm). That arm asks `interpreter_run_abi`
(`src/compiler/70.backend/backend/interpreter_run_abi.spl:97`) for a binding.
`interpreter_run_abi` handles only a short list of names:

- `rt_xxh3_128_text`;
- process and file open;
- `rt_string_data` and `rt_string_len` (for `sffi.fs`);
- `rt_get_args`;
- collection-capture notes.

For every other extern, including `rt_atomic_int_new` and `rt_mutex_new`, it
returns `None`. The call then falls through to the extern's empty body, and
the handle is not an `Int`. `handle <= 0` then hits the `case _` arm of
`HirBinOp.LtEq` in `interpreter_binop.spl` and raises `invalid operands for
<=`.

`rt_atomic_int_new` itself is defined in the linked core-C runtime. The gap
is the interpreter's binding table, not the runtime. On `release/1.0.0`,
`interpreter_run_abi.spl` still has no atomic or mutex binding.

The P4 error text drops the span: `driver.spl:146` formats only
`e.message`. That is why this took a bisect to find.

## Fix direction

Either:

- bind the core runtime handle externs (`rt_atomic_int_*`, `rt_mutex_*`,
  ...) in `interpreter_run_abi`; or
- fail closed on any unbound extern with an error that names it, instead of
  falling through to an empty body.

In the same change, include the span in the `Interpret error` message.

Related: `unregistered_extern_silent_nil_2026-08-01`.
