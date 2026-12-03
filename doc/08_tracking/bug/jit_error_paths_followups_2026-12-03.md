# Follow-ups to the seed JIT error-path parity fix

- **Filed:** 2026-12-03
- **Severity:** P2
- **Status:** OPEN
- **Parent:** `doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md`
  (fixed by PR #13970; independent review verdict LAND-WITH-FOLLOWUP).
- **Affects:** seed Cranelift JIT lane; items 5 and 6 touch every lane.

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

## 3. Tuple read with an out-of-range runtime index still yields nil

`rt_index_get` on a tuple returns nil for an out-of-range or negative index
(`src/compiler_rust/runtime/src/value/collections.rs:7730`), so the JIT prints
`nil` and exits 0. Not covered by the fix.

## 4. Two inlined readers still return 0 out of range

`src/compiler_rust/compiler/src/codegen/instr/calls.rs:899` (the
`rt_bytes_u8_at` arm of `compile_inline_bytes_u8_at`, `trusted_array ==
false`) and `:1044` (`compile_inline_bytes_le_at`). Whether an index
expression in source can reach either is unconfirmed.

## 5. Lane-shared changes are not bootstrap-verified

The `!` lowering, the `rt_panic` text and exit 1 for `rt_panic` and the
contract checks changed on every lane, including the C runtime
(`src/runtime/runtime_contracts.c`). No bootstrap was run on them.

## 6. A compiler worker's panic or assert now classifies as ERROR

With exit 1 instead of `abort()`, `build_outcome_classify_status`
(`src/compiler/80.driver/driver_build/build_outcome.spl:104`) sees an ordinary
non-zero exit, not a signal, so a worker that panics or fails an assert is
reported as ERROR rather than CRASHED. Confirm that this is intended.

## 7. JIT detection by type name

`jit_reports_runtime_errors`
(`src/compiler_rust/compiler/src/codegen/instr/helpers.rs:531`) decides by
`std::any::type_name::<M>().contains("JITModule")`. Replace it with an
explicit flag on the codegen context.
