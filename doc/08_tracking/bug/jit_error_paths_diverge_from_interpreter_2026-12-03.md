# Seed JIT error paths diverge from the interpreter (silent success, wrong exit codes)

- **Filed:** 2026-12-03
- **Severity:** P1 — a failing program prints a value and exits 0
- **Status:** OPEN
- **Affects:** seed Cranelift JIT lane (`simple run` default for any `fn main`
  program, and mainless scripts under `SIMPLE_JIT_SCRIPT_ENTRY=1`). The
  interpreter is correct in every case below.
- **Blocks:** default-on for `SIMPLE_JIT_SCRIPT_ENTRY`
  (`doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md`).
- **Found while:** building the parity corpus for PR #13925.
- **Binary:** seed built from `1286c4c5909` (`release/1.0.0`),
  `cargo build --release --bin simple`, sha256 `5b6a5279...baa8459`.
  Interpreter column: `SIMPLE_EXECUTION_MODE=interpret`. JIT column: default
  `simple run`, no demotion recorded.

## Summary

| # | case | interpreter | JIT |
|---|---|---|---|
| 1 | out-of-bounds index | `array index out of bounds: index is 7 but length is 3`, exit 1 | prints `0`, continues, exit 0 |
| 2 | division by zero | `error[E2001]: division by zero`, exit 1 | locals: SIGILL, exit 132, no message. Module globals: prints `0`, continues, exit 0 |
| 3 | `opt!` on `None` | `force unwrap failed: expected Some or Ok`, exit 1 | prints an empty line, continues, exit 0 |
| 4 | failed `assert` | `assertion failed`, exit 1 | `Assertion violation in function 'main'`, abort, exit 134 |
| 5 | `panic("boom")` | `panic: boom`, exit 1 | abort, exit 134, message not printed |

Cases 1, 2 (globals) and 3 are the serious ones: the program reports success.
Cases 2 (locals), 4 and 5 stop, but with a signal exit code instead of 1 and,
for 2 and 5, without the message.

## Repros

Each prints `start` first on both engines.

```simple
# 1. out-of-bounds index
fn main():
    val xs = [1, 2, 3]
    val k = 7
    print "start"
    print xs[k]
    print "after"
```

```simple
# 2a. division by zero, locals (JIT: SIGILL, exit 132)
fn main():
    val a = 10
    val z = a - 10
    print "start"
    print a / z
    print "after"
```

```simple
# 2b. division by zero, module globals (JIT: prints 0, exit 0)
# mainless; run with SIMPLE_JIT_SCRIPT_ENTRY=1 on a seed carrying PR #13925
val a = 10
val z = a - 10
print "start"
print a / z
print "after"
```

```simple
# 3. force unwrap of None
fn find(n: i64) -> i64?:
    if n > 0:
        return Some(n)
    None
fn main():
    val m = find(-1)
    print "start"
    print m!
    print "after"
```

```simple
# 4. failed assert
fn main():
    val x = 3
    print "start"
    assert x == 4
    print "after"
```

```simple
# 5. panic
fn boom(n: i64) -> i64:
    if n > 2:
        panic("boom")
    n
fn main():
    print "start"
    print boom(5)
    print "after"
```

## Relation to earlier records

`jit_array_oob_read_leaks_raw_rt_nil_sentinel_2026-08-07` covers case 1 and
is marked `fixed` in `bug_db.sdn`. The sentinel `3` no longer leaks (the read
now yields `0`), but the missing trap that record also names is still there:
exit 0, no error. Case 1 is kept here for that reason.

## Side observation (interpreter, not part of this bug)

The mainless form of repro 4 on the interpreter printed `start` twice and
exited 101 instead of 1. Investigated and fixed 2026-12-03:
`mainless_failed_assert_runs_twice_exit_101_2026-12-03.md` (module-level
`assert` raised a Rust panic; the JIT lane's panic arm re-ran the already
started program on the interpreter). That record also names one place this
bug's fix must keep in mind: an `Err` from `em.execute("main")` is still
treated as "nothing ran" and falls back.

## Expected

The JIT reports the same error text and exit 1 as the interpreter for all
five cases, or the module is demoted before it runs.
