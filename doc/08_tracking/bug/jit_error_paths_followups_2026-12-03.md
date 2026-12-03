# Follow-ups to the seed JIT error-path parity fix

- **Filed:** 2026-12-03
- **Severity:** P2
- **Status:** OPEN
- **Parent:** `doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md`
  (fixed by PR #13970; independent review verdict LAND-WITH-FOLLOWUP).
- **Affects:** seed Cranelift JIT lane; items 5 and 6 touch every lane.
- **Items 2-7:** resolved on `work/jit-robust-followups-20261203` (see each
  item). Item 1 and the full-bootstrap half of item 5 stay open.

Items the fix left open. Line numbers are on the PR #13970 branch.

## 1. Perf: tight `[i64]` index loop is over the 3% bar

`s = s + xs[i]` on `[i64]`, 1.2 G reads, eight source variants: -6.9% to
+14.4% against the unmodified seed, mean +5.0%, measured at load 12-28. The
result depends on code layout (variants differ only in code after the loop or
in whether the loop sits in `main`). The check adds no instruction to the
in-bounds path; the cause of the spread is not established. Numbers, binary
hashes and the gdb recipe are in the parent record.

Next step: report through a Cranelift trap code plus a SIGILL/SIGSEGV handler
(no call site in the reader), or restructure the `[i64]` reader so its join
does not depend on register choice.

## 2. JIT `for` loop walks the live array, not a snapshot

The interpreter iterates a snapshot. The JIT walks the original length over
the live array, so a body that shrinks the array reads past the end. Before
the fix that read 0 and the program exited 0 with a wrong sum (6 where the
interpreter gives 21); it now exits 1 with `array index out of bounds`.
Neither matches the interpreter.

**Fixed (JIT lane).** Semantics: `for x in xs` yields the elements `xs` held
at loop entry. Arrays are values, the interpreter iterates a copy
(`iter_to_vec`), and the pure-Simple compiler treats a body that changes the
array it iterates as a defect (E1048, `35.semantics/safety_checker.spl`)
because its own lowering, like the seed's, walks the array in place with the
length read once. No guide page states the rule; "length snapshot" alone is
what produced 6 for 21.

The JIT lowering (`mir/lower/lowering_stmt.rs`) now walks a private
`rt_array_copy` when the loop body may change the iterated place through its
name (`array_move::stmts_may_change_place`): a mutating method, an index or
plain assignment, the array as an argument, a closure capturing it. The copy
is freed where the loop exits and on a `return` out of the body. A body that
only reads the array (`xs[i]`, `xs.len()`, a nested `for y in xs`) or never
names it keeps the in-place walk. An unconditional copy was rejected: nothing
frees it on the AOT lanes, and on the JIT a first version that copied on any
mention cost 8x on a 4-element loop and leaked 2.5 GB over 30M early returns.

Measured (release seed, base sha256 `48e1e82e...`, fix `8a11da5c...` (the
for-loop lowering is the same in the final binary), six
alternating runs, load 12-17, min wall / peak RSS):

| loop | base | fix |
|---|---|---|
| `[i64]` 4M x 60, body does not name the array | 0.60 s / 78 MB | 0.60 s / 78 MB |
| same, body reads `xs.len()` | 0.65 s | 0.64 s |
| 4-element array, 30M loops, body reads `xs.len()` | 0.44 s | 0.45 s |
| same, with an early `return` | 0.38 s / 29 MB | 0.39 s / 28 MB |
| `[i64]` 4M x 60, body writes `xs[0]` | 1.32 s / 78 MB (wrong elements) | 1.47 s / 93-101 MB |
| 4-element array, 30M loops, body writes `small[0]` | 0.72 s | 3.80 s / 28 MB |

So 0% for loops that do not change their array, and about 100 ns per loop
entry plus one copy for those that do.

Not covered, stated:

- A change that reaches the array through another name: a callee given the
  owning object while `self.items` is iterated, an alias. The loop still
  walks the live array there.
- An iterable that is not statically an array (an untyped parameter).
- A `return` out of a loop inside a lambda body or an inlined BDD example
  leaves that loop's copy unreleased.
- AOT lowering (seed `native-build`, every bootstrap stage) is unchanged: it
  has no release for the copy. The pure-Simple native lane is unchanged too.

Tests: `driver/tests/jit_error_paths_parity.rs` (`for_loop_*`, six programs:
pop, push, overwrite, `[u8]`/`[f64]`/`[u64]`/text, field place, callee,
nesting, `break`, `return`), `mir/lower/tests/for_entry_snapshot_tests.rs`
(14 MIR-shape pins, AOT included).

## 3. Tuple read with an out-of-range runtime index still yields nil

`rt_index_get` on a tuple returns nil for an out-of-range or negative index
(`src/compiler_rust/runtime/src/value/collections.rs:7730`), so the JIT prints
`nil` and exits 0. Not covered by the fix.

**Fixed (JIT lane).** Two paths, not one: a statically typed tuple never
reached `rt_index_get`; `t[k]` lowered to `rt_tuple_get(t, k)`, which answers
nil past the end and reads a negative index as a huge unsigned one. On the JIT
lane `t[k]` now lowers to `rt_index_get` unless `k` is a literal inside the
static arity (`mir/lower/lowering_expr_struct.rs`); AOT lowering keeps
`rt_tuple_get` for every index. The tuple arm of the Rust `rt_index_get`
counts a negative index from the end, as the interpreter does, and reports
`tuple index out of bounds: index is K but length is N`, exit 1, while
seed-JIT code runs. `rt_tuple_get` itself is unchanged on purpose: destructuring
and tuple-typed patterns read through it. No new `rt_*` symbol.

Lane-shared part, stated: the negative-index wrap in the Rust `rt_index_get`
tuple arm (it was nil) reaches an untyped receiver on every lane that links
the Rust runtime. The C runtime's `rt_index_get` was not read for tuples and
is not changed.

Cost: a runtime-index tuple read on the JIT goes through `rt_index_get`
instead of `rt_tuple_get`: 30M reads 0.22 s -> 0.48 s (min of six), about
9 ns per read. Literal-index reads are unchanged.

Tests: `out_of_bounds_tuple_read_is_an_error`,
`out_of_bounds_negative_tuple_index_is_an_error`,
`tuple_reads_in_range_are_values` (negative in range, nil element);
`index_get_tuple_negative_index_counts_from_the_end` in the runtime crate;
`tuple_index_reader_depends_on_the_lane_and_the_index` (MIR, JIT and AOT).

`t.get(i)` enters through `rt_get`, which shared `rt_index_get` for a tuple;
it keeps its nil outside the tuple, as on the interpreter
(`tuple_get_past_the_end_stays_nil_on_both_engines`).

Known consequence, filed as
`doc/08_tracking/bug/jit_tuple_pattern_no_arity_test_2026-12-03.md`: a tuple
pattern carries no arity test (`sequence_condition_typed` adds one for array
patterns only). On an untyped subject, `case (a, b, c)` against a 2-element
tuple used to bind nil and take that arm; it now stops with the tuple error
on the element read. The interpreter takes the next arm.
`val (a, b, c) = two_tuple` is an error on both engines now (it bound nil on
the JIT).

## 4. Two inlined readers still return 0 out of range

`src/compiler_rust/compiler/src/codegen/instr/calls.rs:899` (the
`rt_bytes_u8_at` arm of `compile_inline_bytes_u8_at`, `trusted_array ==
false`) and `:1044` (`compile_inline_bytes_le_at`). Whether an index
expression in source can reach either is unconfirmed.

**Reachable, and correct as they are; not changed.** No index expression
reaches them: MIR and HIR lowering never emit `rt_bytes_u8_at`,
`rt_bytes_u32_le_at` or `rt_bytes_u64_le_at` (`xs[i]` on `[u8]` goes to
`rt_typed_bytes_u8_at`, which #13970 covers). User code reaches them only by
declaring the extern (`extern fn rt_bytes_u8_at(arr: [u8], idx: i64) -> i64`,
142 `.spl` files do). For that call the interpreter's own answer out of range
is 0 (`interpreter_extern/sffi_array.rs`, `unwrap_or(0)`), so the two engines
already agree; a trap here would create a divergence. Pinned by
`extern_byte_readers_answer_zero_out_of_range_on_both_engines`. If the extern
contract itself should become an error, that is a change to the interpreter
and the C runtime first.

## 5. Lane-shared changes are not bootstrap-verified

The `!` lowering, the `rt_panic` text and exit 1 for `rt_panic` and the
contract checks changed on every lane, including the C runtime
(`src/runtime/runtime_contracts.c`). No bootstrap was run on them.

**C runtime verified with clang 23.1.0; no bootstrap run** (35-48 GB free,
under the 70 GB bar).

- `check-c-runtime-compiles-push.shs`: selftest 14/14; `runtime_contracts.c`
  and `runtime_native.c` compile (neither is among the failures). The gate's
  verdict on this host is FAIL for 18 other files, none touched by #13970 and
  none naming the changed symbols: SVE/AVX-512 providers, `windows.h` and
  Darwin selfchecks, baremetal startup fragments.
- A fork-per-case harness linking `runtime_native.c` + `runtime_contracts.c`:
  `simple_contract_check` and `_msg` exit 1 with `assertion failed: ` for
  kind 5 and without it for a precondition; `rt_trap_index_oob` and
  `rt_trap_div_zero` exit 1 with the interpreter's text; a passing check
  returns.
- Selfchecks built and run against the changed `runtime_native.c`:
  `rt_array_hardening` (90 checks), `rt_index_get_packed_tagged` (105),
  `rt_index_get_text_codepoint` (4), `rt_array_min` (24),
  `rt_array_packed_reverse_index_enumerate` (65). All pass.

Still open: the `!` lowering and exit 1 through a full bootstrap.

## 6. A compiler worker's panic or assert now classifies as ERROR

With exit 1 instead of `abort()`, `build_outcome_classify_status`
(`src/compiler/80.driver/driver_build/build_outcome.spl:104`) sees an ordinary
non-zero exit, not a signal, so a worker that panics or fails an assert is
reported as ERROR rather than CRASHED. Confirm that this is intended.

**ERROR is right; documented, and one guard fixed.** The classifier's
contract is the wait status: ERROR is a clean non-zero exit with its
diagnostic captured, which is what a reported panic now is. Consumers:

- failure counting (`build_outcome_is_failure`): both kinds count.
- go-to-end ICE recovery (`ice_crash_retry_allowed`,
  `ice_boundary_attribute_dead_worker`, `native_build_relaunch_past_ice_crashes`):
  keyed on any non-zero exit plus the open breadcrumb, never on the signal.
  Only SIGKILL/SIGTERM, status -1 and a timeout are excluded.
- `builder_failure_class_v1`: `ERROR` + exit 1 is `compile-failure`,
  `CRASHED` + signal is `compiler-crash` (bounded retry). A deterministic
  panic is not worth a retry.
- `scripts/check/check-native-build-not-crashing.shs` was the one false
  green: it passed any non-signal status, so a driver that panicked before
  its first `[build]` line (rc 134 before, a CRASH) became rc 1, a pass. It
  now also reads the log for the runtime's fatal reports (`panic: `,
  `assertion failed: `, `... violation in function '`); three selftest rows.

- the spec runner (`src/app/test_runner_new/test_runner_single.spl`) reuses
  the same vocabulary; a spec child that panics is a failed spec under either
  label. Its signal-specific branches (`child-died-by-signal`) were not
  audited line by line.

The rule is written into the header of `build_outcome.spl`.

## 7. JIT detection by type name

`jit_reports_runtime_errors`
(`src/compiler_rust/compiler/src/codegen/instr/helpers.rs:531`) decides by
`std::any::type_name::<M>().contains("JITModule")`. Replace it with an
explicit flag on the codegen context.

**Fixed, and it was a live bug.** A module of 64 or more functions is
translated on parallel workers through `XlateModule`, whose type name does
not contain `JITModule`, so their code carried none of the #13970 checks: an
out-of-bounds read in such a module printed 0 and exited 0. The lane is now a
flag the backend sets (`CodegenBackend::jit_runtime_errors`, true only in
`JitCompiler`), carried through `XlateInputs` into
`InstrContext::jit_runtime_errors` on the calling thread and on workers. The
FAM-ABI and sandbox conditions are unchanged.

Tests: `out_of_bounds_read_in_a_module_translated_on_workers_is_an_error`
(80 functions; red before), `codegen_aot_inline_reader_does_not_call_the_jit_error_reporter`
(an AOT object never relocates to `rt_trap_index_oob`).

Exposure: this turns on the #13970 checks, for the first time, in every JIT
module of 64 or more functions. Checked on 65 real scripts (60 specs sampled
across `test/01_unit`, the large `fn main` apps, examples), base seed against
fix, default `run` mode: no exit code changed (49 x 0, 13 x 1, 2 timeouts on
both); three stdout differences, all timing text. Weak evidence, stated: 63
of the 65 demote to the interpreter on both seeds, so only two ran as JIT
code. A latent out-of-bounds read in a large JIT module now exits 1 where it
read 0. Perf, a `while` index loop over `[i64]` in an 81-function module,
400M reads, min of six at load 16: 0.88 s base (no check), 0.96 s fix.

Two other sites still test the module's type name
(`common_backend.rs` `is_jit_module` for global linkage, `xlate_view::is_jit_module`);
they are outside this record.
