# Seed JIT error paths diverge from the interpreter (silent success, wrong exit codes)

- **Filed:** 2026-12-03
- **Severity:** P1 — a failing program prints a value and exits 0
- **Status:** FIXED (2026-12-07, `goal-a3-a1-v1`) — verified on linux-aarch64 Rust parity suite and strict Cranelift JIT SSpecs. All five cases match the interpreter.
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

## Fix (2026-12-03, `work/jit-error-paths-parity-20261203`)

Each case now prints the interpreter's error text on stderr and exits 1 on the
JIT, with no output after the failing statement.

| # | root cause | fix |
|---|---|---|
| 1 | The inlined array readers (`compile_inline_array_get`, `_word`, `compile_inline_bytes_u8_at`, the typed word readers) branched to the join block with nil/0 when out of range; `rt_index_get` and `rt_typed_f64_at` returned nil/0.0. | The out-of-range edge goes to a cold block that calls `rt_trap_index_oob(array, index)`. The two out-of-line readers report through the same function while `rt_is_jit_runtime()` holds. Negative indexes still count from the end; only a normalized index outside the array is an error. A missing dict key is still nil on both engines. |
| 2 | No zero-divisor check. A runtime zero gave 0 (aarch64 `sdiv`/`udiv` do not trap); a divisor folded to a constant 0 became a Cranelift trap (SIGILL). Module globals with a computed initializer are typed ANY and divide through `rt_any_div`, which answered 0 by design. | `/` and `%` on integers test the divisor first and call `rt_trap_div_zero` from a cold block. The Rust `rt_any_div` / `rt_any_mod` call it while `rt_is_jit_runtime()` holds; on every other lane they keep the documented answer 0 (three-lane contract, `test/01_unit/runtime/runtime_any_ops_contract_test.shs`), and the C twin is untouched. Float division and the `INT64_MIN / -1` wrap are unchanged. |
| 3 | `lower_try` lowered `!` on a nullable subject to `rt_unwrap_or_self`, the identity on nil. On an `Option`/`Result`-typed subject `!` shared the `?` lowering: `Err` returned early from the enclosing function and `None` continued with a nil payload. A nil object reached the next field read (SEGV). | Every `!` branch is "absent -> `rt_panic("force unwrap failed: expected Some or Ok")`, else the previous unwrap". `?` is unchanged. |
| 4, 5 | The Rust runtime's `rt_panic` and `simple_contract_check*` called `abort()`; `rt_panic` printed the bare message. The C twin of `rt_panic` already exited 1; the C contract checks aborted. | Both lanes exit 1. `rt_panic` prints `panic: <msg>`; a failed `assert` prints `assertion failed: Assertion violation in function '<f>': contract condition failed`. |

Scope:

- The codegen checks for cases 1 and 2 are emitted only for the ordinary JIT
  (`jit_reports_runtime_errors`: a `JITModule`, not sandboxed). AOT objects and
  sandboxed modules keep their previous code. Out-of-bounds reads in
  native-built binaries still yield nil/0; not changed here because no
  bootstrap could be run on this host to prove the compiler sources never rely
  on it.
- Shared by every lane: the `!` lowering, the `rt_panic` text, and exit 1 for
  the Rust `rt_panic` and for the contract checks (Rust and C). A native
  (`compile --native`) build of an indexing and dividing program is
  byte-identical on both seeds.
- New `rt_*` symbols: `rt_trap_index_oob`, `rt_trap_div_zero` (Rust runtime,
  C twins in `runtime_native.c`).

Message differences that remain (exit code and the quoted substring match):

- `!`: the JIT prints `panic: force unwrap failed: expected Some or Ok`; the
  interpreter adds `, got Option::None` / `got Result::Err(..)`.
- `assert`: the interpreter prints `<file>:<line>:<col>: assertion failed:
  condition evaluated to false`; the JIT names the function, not the position.
- Tuple destructuring of a too-short array (`val (a, b, c) = [1, 2]`): the
  interpreter fails at the first read of `c` (`variable c not found`), the JIT
  now fails at the binding (`array index out of bounds`). Both exit 1; before
  the fix the JIT printed `nil`, `0` and exited 0.
- `for x in xs:` whose body shrinks `xs`: the interpreter iterates a snapshot
  (sum 21 for six elements popped down to two). The JIT walks the original
  length over the live array; it used to read 0 past the end (sum 6, exit 0)
  and now stops with `array index out of bounds`, exit 1. Neither JIT result
  matches the interpreter; the loop lowering is a separate defect.

### Tests

`src/compiler_rust/driver/tests/jit_error_paths_parity.rs`, 22 cases. Each
program runs under `SIMPLE_EXECUTION_MODE=interpret` and `=jit`; the JIT run
sets `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1` so a demotion fails the
test. Error cases assert exit 1, stdout `start\n` and the message substring on
both engines; four control cases assert identical successful output (one of
them `print h!` and `h! + 1.0` on an `f64?`, which printed raw bits on the
unmodified JIT and is fixed by the `!` lowering). On the
unmodified seed 11 of the first 13 fail; all 22 pass on the fixed seed.

Also run on the final source: `cargo test -p simple-compiler --lib -- codegen
hir::lower mir:: jit_sandbox`, 2719 passed, 2 failed
(`deref_assignment_after_multiline_call_lowers_to_mir`, a parse error, and
`seed_builtin_discriminants_are_the_declared_ordinal`; neither is in code this
change touches, and neither was run on the unmodified tree). 12 specs under
`test/01_unit/lib/common` and one `lint` gave the same exit code and result
line on both seeds. Driver tests `interpreter_jit` (119), `jit_use_lazy_tests`
(5) pass; `jit_extern_native_link_tests` 14 of 15 and
`native_untyped_packed_index_parity` 5 of 6, the two failures reproduced with
the unmodified seed binary (`array_dot_from_iter` unresolved under strict JIT;
`compile --native` refusing `inflate_bounded: [TryOperator]`). No bootstrap
was run. Of the 237 integration test files under `compiler/tests`, 12 of the
72 `*jit*` files were run: 11 pass, and `erased_scalar_boundary_jit` fails 1
of 3 (`erased_ints_reach_typed_i64_params_untagged`, exit 3 on the unmodified
seed binary as well). The other 225 files were not run.

### Performance

aarch64, 20 cores, load 12-28. base `bcd591c1...9278bb56` (seed at
`782bad6dd40`). JIT lane, order alternated per round, user CPU seconds,
minimum of n runs. Two new binaries: `30e24c30...fc0b3562` (n=8, and the
eight-variant row) and `1077cb14...439202ea`, which differs only in the
sandbox allow-list and the FAM-ABI exclusion (n=5, in brackets). The branch
tip builds `49e6d93a...c3e2788c`: the same code generator, with the Rust
`rt_any_div` / `rt_any_mod` error limited to JIT runs (spot check, n=3: index
loop 2.28 vs 2.49, division loop 1.94 vs 1.94).

| workload | base | new | change |
|---|---|---|---|
| nbody, 2 M steps (`[f64]` reads) | 1.71 [1.65] | 1.69 [1.67] | -1.2% [+1.2%] |
| binary_trees, depth 15 | 2.72 [2.47] | 2.70 [2.53] | -0.7% [+2.4%] |
| `n / i + n % i`, 600 M iterations | 1.94 [1.94] | 1.94 [1.93] | 0.0% [-0.5%] |
| `pick(i)!`, 6 M iterations | 1.11 [1.34] | 1.11 [1.36] | 0.0% [+1.5%] |
| `s = s + xs[i]` on `[i64]`, 1.2 G reads, 8 source variants | 2.16-2.22 | 2.01-2.47 | -6.9% to +14.4%, mean +5.0% (n=5-8 each) |
| the same, two of the variants on the final binary | 2.17, 2.18 | 2.49, 1.91 | +14.7%, -12.4% (n=5) |

The `[i64]` rows are over the 3% bar on five of the eight variants (+4.5,
+5.5, +7.4, +13.8, +14.4; the other three are -6.9, 0.0, +1.4). The variants differ
only in code after the loop or in whether the loop sits in `main`. What is
known:

- The check adds no instruction to the in-bounds path: the Cranelift IR of
  the loop differs only in the cold block. In the disassembly every temporary
  sits two registers later, and where the loaded word no longer shares the
  join register there is one unconditional branch after the untag shift.
- The base binary has that same branch on six of the eight variants (the
  loaded word shares the join register only in two), all at 2.16-2.22 s, so
  that branch alone does not explain the spread.
- Three forms of the cold block were built and measured (reporter then trap;
  reporter then an edge to the join block passing the old constant; the same
  with a constant made after the call). All three moved the same loop by
  +9..14%.

The disassembly was taken with gdb: run the seed under `gdb -batch`, `kill
-INT` it about 2 s in (it stops in `rt_pool_safepoint`, called once per loop
iteration), then `frame 1` and `x/90i $pc-100`.

Not established: why the new binary's time varies with code after the loop
while the base binary's does not. Options if the owner wants the row inside
3%: report through a Cranelift trap code and a signal handler (no call site
in the reader), or restructure the `[i64]` reader so its join does not depend
on register choice.

### Follow-ups

Open items left by this fix (perf bar on the `[i64]` loop, `for` over a live
array, tuple index, two inlined readers, bootstrap verification, worker
ERROR/CRASHED classification, JIT detection) are tracked in
`doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md`.

### Not fixed here

- `scripts/check/check-runtime-contract-provider-native.shs` fails to link on
  the unmodified tree (`rt_value_is_float` and nine more undefined); the fix
  adds `rt_trap_div_zero` to that list.

## Verification (2026-12-07, `goal-a3-a1-v1`, linux-aarch64)
- `cargo test -p simple-driver --test jit_error_paths_parity`: 98 passed, 0 failed.
- `test/01_unit/compiler/jit_parity/jit_error_paths_repro_spec.spl`: 1/1 PASS (verifies all 5 error classes — OOB index, div-by-zero locals & module globals `SIMPLE_JIT_SCRIPT_ENTRY=1`, force-unwrap of `None`, failed `assert`, `panic` — exit 1 with matching interpreter diagnostics under `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`).
- `test/01_unit/compiler/jit_parity/jit_error_paths_prevention_spec.spl`: 2/2 PASS (modulo-by-zero, negative indexing, passing force-unwrap/assert controls, trap symbol pins).
- Close evidence: `reproducer=test/01_unit/compiler/jit_parity/jit_error_paths_repro_spec.spl`, `prevention=test/01_unit/compiler/jit_parity/jit_error_paths_prevention_spec.spl`.

## Update 2026-12-04

The blocker on default-on is cleared (fixes #13970, #14018, #14043, #14055,
#14102, #14127). `SIMPLE_JIT_SCRIPT_ENTRY` is now default-on; a 331-script
mainless corpus showed no JIT divergence. See the plan doc, "Default-on".
