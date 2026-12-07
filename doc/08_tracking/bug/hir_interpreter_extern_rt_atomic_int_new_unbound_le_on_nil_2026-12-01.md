# P4 `test` dies with `invalid operands for <=`: the HIR interpreter has no binding for `rt_atomic_int_new`

- **Date:** 2026-12-01
- **Status:** FIXED (`rt_atomic_int_*`, `rt_mutex_*`, `rt_thread_local_*`, and `rt_atomic_bool_*` bound in `interpreter_run_abi.spl`; unbound externs fail closed in `interpreter_calls.spl:654`; `driver.spl:149` includes `at {file}:{line}:{col}` span; verified via `interpreter_extern_atomic_mutex_spec.spl` 5/5, `interpreter_unbound_extern_error_spec.spl` 5/5, `interpreter_option_methods_tls_spec.spl` 7/7).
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
is the interpreter's binding table, not the runtime. At the time of filing, `interpreter_run_abi.spl` had no atomic or mutex
binding (added by #13194).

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

## Follow-up 2026-12-01 (Option methods, thread-local, atomic bool)

Evidence is from the Rust seed interpreter hosting the pure-Simple HIR
interpreter (diagnostic), seed sha256 `eece4cb598572b8f…`
(`simple.seed-rev` `91e117e0c99a`). Spec:
`test/01_unit/compiler/backend/interpreter_option_methods_tls_spec.spl`.
Red: 1 of 6 passed. Green: 7 of 7 passed.

- **Option receiver methods.** `eval_builtin_method`
  (`interpreter_control.spl`) had no arm for `Value.Option`, so
  `x.is_none()` failed with `unresolved method call: is_none (receiver kind
  option)`. It now answers `is_some`, `is_none` and `unwrap` on a boxed
  `Some`/`None`; `unwrap` of `None` is an error (`unwrap of None`), never nil.
- **Flat optionals.** `rt_mutex_lock` returns the protected value bare
  (`Value.Int`), so `val current: T? = rt_mutex_lock(h)` then
  `current.is_none()` failed with `receiver kind i64`. On the unresolved path
  only, a bare value or nil answers those three methods when the receiver is
  statically optional. That means `has_type_` with an `Optional` type, or else
  the declared type on the receiver's symbol. Lowering leaves `has_type_` false
  on locals, the same thing `expression_core.spl` measured for `keys`/`values`.
  A receiver that is not statically optional still raises the
  unresolved-method error (`5.is_none()` on an `i64` is tested), so nil
  acceptance is not widened. Limits: the receiver must be a local or
  parameter with a declared `T?` type. An unannotated `val x = m.lock()` still
  errors. The symbol-type fallback has been run only seed-hosted; it reads
  the symbol id the same way `resolve_sym_name` does.
- **Mutex.** `Mutex.lock()`, `Mutex.try_lock()` (flat nil while the lock is
  held) and `mutex_with_lock` from the real `mutex.spl` now round-trip. The
  spec runs them as one module because of the next item.
- **Still open:** the imported round-trip
  (`use std.nogc_sync_mut.concurrent.mutex.{Mutex, ...}`) fails with
  `no such field: _handle`. A class instance returned across a provider call
  loses its fields. Filed separately:
  `hir_interpreter_provider_class_instance_loses_fields_2026-12-01.md`.
- **Bindings.** `rt_thread_local_new/get/set/get_i64/set_i64/free` and
  `rt_atomic_bool_new/load/store/swap/compare_exchange/fetch_and/fetch_or/fetch_not/free`.
  Each is an O(1) handle table, reached by a prefix check like #13194's. A
  stale or foreign handle is an error that names the extern. A fresh
  thread-local slot reads 0 from the `i64` ABI, as `runtime_thread.c` does, and
  nil from the tagged ABI.

## Fail-closed evaluation (not landed)

The probe made `call_hir_function` return `unbound extern <name>` for an
extern with an empty body and no binding. A positive control (a provider calling
`rt_file_exists`) failed with `unbound extern rt_file_exists: the HIR
interpreter has no binding for it`, which shows the probe fires. Measured
over the 19 interpreter-backend specs, plus the new spec (7/7 under the
probe), in `test/01_unit/compiler/backend/`: 16 passed, and
3 failed identically with and without the change. So the specs show no new
breakage. The same 3 specs fail the same way on pristine
`origin/release/1.0.0`, so they were already failing:

- `interpreter_backend_desugared_merge_spec`: 2 failures,
  `invalid operands for +`.
- `interpreter_binary_file_abi_spec`: 1 failure.
- `interpreter_process_governor_abi_spec`: 2 failures. #13194's generic
  `rt_atomic_int_` prefix answers non-governor owners, but the spec expects
  `None`. The spec also expects the governor's "was not issued" error.

It was not landed because of the runner's own startup path. That path is
`test_db_lane_main` → `std.nogc_sync_mut.io.file_ops`
(`file_exists`, `file_size`, `file_atomic_write`), and it calls
`rt_file_exists`, `rt_file_size` and `rt_file_fsync`. None of them has an HIR
interpreter binding, and many more `rt_*` externs are also unbound:
`interpreter_run_abi.spl` binds only a few dozen names. This was found by
static census; the runner was not run, because no P4 binary was used here. So
today they return nil, and fail-closed would turn the P4 runner's first file
probe into a hard error. Fail-closed needs the runner's file, env and process
externs bound first. Until then, the fallthrough stays the
`unregistered_extern_silent_nil` class.
