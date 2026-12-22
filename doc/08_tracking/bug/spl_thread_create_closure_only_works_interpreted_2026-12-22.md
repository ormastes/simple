# `spl_thread_create` accepts a closure that only the interpreter can run

**Status:** open for the extern; the one library caller is fixed.
Found 2026-12-22.

**Owner:** compiler (extern argument check) / `nogc_async_mut/thread_sffi.spl`.

## Repro

```simple
extern fn spl_thread_create(entry_point: i64, arg: i64) -> i64
fn body(a: i64) -> i64:
    print "worker ran a={a}"
    0
fn main():
    val n = 41
    unsafe(capabilities: [ffi]):
        print "started={spl_thread_create(\: body(n), 0) > 0}"
```

- Interpreter: the worker runs.
- JIT: `started=false`, with `rt_thread_spawn_isolated expects first argument to
  be a closure or function`. The symbol is not in the Rust runtime, so the call
  is bridged to the interpreter and the closure arrives as an integer.
- Native: `started=true`, then the process dies (Bus error). The C function
  calls its first argument as a code address, but it is a closure value.

The parameter is declared `i64`, yet the compiler accepts a closure for it
without a diagnostic. That is the defect left open.

`HttpServer` had this call. It now uses `thread_spawn_with_i64_args_id` and
`thread_join_by_id`, checked with a small program in all three lanes. The two
families must not be mixed: `spl_thread_join` expects a different handle layout.
