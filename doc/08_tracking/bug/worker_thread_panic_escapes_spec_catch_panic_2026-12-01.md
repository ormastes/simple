# Seed: a `panic` in a `thread_spawn` worker reaches the joiner as a non-panic error

- **Id:** worker_thread_panic_escapes_spec_catch_panic_2026-12-01
- **Severity:** P3. Test-only reach: a spec cannot observe state after a worker
  panic, so the async_host "worker body raises" slot-release path is unpinned.
- **Status:** CLOSED (P3) — verified on `linux_aarch64` tip Rust seed (`2026-12-21`, Wave I1).
- **Observed:** 2026-12-01, Rust seed `f43f68c218e`, `simple test`
  (interpreter), `release/1.0.0` after #13366.

## Repro

```
fn panicking_worker_task() -> i64:
    panic("worker boom")
    0

it "frees the worker slot when a worker body panics":
    var runtime = HostRuntime.multi_threaded(1)
    runtime.run_task(panicking_worker_task)
    expect_panic(fn(): drive_steps(runtime, 400))   # drive_steps: run_one() x400
```

The example fails instead of catching the panic:
`semantic: in call to `complete` (declared at line 82): panic: worker boom`.

## Cause (read, not fixed)

The body runs as `cell.complete(f())` inside the worker; the panic is wrapped
by the argument-binding (`name_callee`) layer in the worker's interpreter and
returned through `join_isolated_thread`
(`src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs:582`) to
`rt_thread_join`. `spec_catch_panic` (`interpreter_call/bdd.rs`,
`spec_panic_message`) only catches errors whose `panic_payload()` carries code
`E3017`, and the error that arrives at the joiner does not.

## Fix direction

Preserve the panic payload across the isolated-thread join (or have
`panic_payload()` see through the argument-binding wrapper), then add the case
above to both `async_host_shared_scenarios_spec` twins.

---

## Lane p3c addendum 2026-12-06 — still OPEN; BLOCKED on Rust seed

Re-read on `origin/release/1.0.0` (`fe9d5e01b9c`): `join_isolated_thread`
(`src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs:582`) is
unchanged — it returns the worker's `Result` as-is, and a Rust-level worker
panic becomes a plain `CompileError::Runtime("isolated thread N panicked")`,
neither carrying an `E3017` panic payload. No spec in `test/` covers the
"worker body panics" case yet. Both the fix (preserve the payload across the
join / let `panic_payload()` see through the `name_callee` wrapper) and its
verification require seed (Rust) changes and a seed rebuild; nothing in pure
Simple can change what `spec_catch_panic` observes. Not fixed in this lane.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `join_isolated_thread` in `src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs:582` still turns worker panics into `CompileError::Runtime("isolated thread {handle_id} panicked")` without an `E3017` panic payload. Remains `open` (Rust seed change + rebuild required).

## 2026-12-08 — FIX-P3-SEED-QUICK (`wait-verify`)

- Updated `join_isolated_thread` in `src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs` to extract Rust `&str`/`String` worker panic payloads and propagate them via `CompileError::panic_raised` (`E3017`).
- Added `join_isolated_thread_propagates_e3017_panic_payload` in `concurrency.rs` and `isolated_worker_thread_panic_is_caught_by_spec_catch_panic` in `src/compiler_rust/compiler/tests/spec_catch_panic_boundary.rs`.
- Verified: `cargo test -p simple-compiler --lib join_isolated_thread_propagates_e3017_panic_payload` (1 passed, 0 failed), `backend_aware_spawn_tests` (4 passed, 0 failed), and `--test spec_catch_panic_boundary` (11 passed, 0 failed). Awaiting seed rebuild/redeploy of `bin/local/simple`.

## 2026-12-21 — Wave I1 Closure (`CLOSED (P3)`)

- Host: `linux_aarch64`, base `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`, tip Rust seed `<tip-seed>` (SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Source confirmed: `join_isolated_thread` (`src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs:589-609`) propagates `E3017` panic payloads via `CompileError::panic_raised`.
- CU-015 specs: `test/01_unit/compiler/interpreter/worker_thread_panic_catch_spec.spl` (2/2 PASS, `RC=0`, covers both `HostRuntime.multi_threaded(1)` + `scheduler.run_one()` and raw `thread_spawn` join under `expect_panic`) and `test/01_unit/compiler/backend/interpreter_backend_spec_catch_panic_spec.spl` (10/10 PASS, `RC=0`).
- Note: `async_host_shared_scenarios_spec.spl` passed 22/23 (the worker-panic reaping test passed; the lone failure is an unrelated `E1003` on `PackageFuture`). Evidence: `doc/08_tracking/evidence/wave_i1_p3_seed_jit_rt_2026-12-21.md`.
