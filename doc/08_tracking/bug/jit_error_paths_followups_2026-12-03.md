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

**Status: FIXED** (branch `work/jit-trap-perf-20261203`). The checks stay
explicit branches to a cold reporter; the typed word readers were reshaped so
the in-bounds path has no taken branch. No signal handler.

### Cause (measured)

Host: aarch64, Cortex-X925 + Cortex-A725 (big.LITTLE). All numbers below are
user-CPU seconds with the process pinned (`taskset`) to one idle X925 core.
The parent record's numbers were unpinned wall time at load 12-28.

- The check costs about 1% on average, not 5-14%. Over 35 source variants of the loop (the eight
  from #13970 plus a sweep that inserts 0-31 statements before the loop), the
  pre-fix seed and the #13970 seed each fall into discrete time classes for
  300 M reads: 0.48-0.50, 0.52, 0.546 and 0.574 s on both, and 0.62 s on the
  #13970 seed only (2 of 35 variants; the pre-fix seed never reached it).
  Mean over the 35 variants: pre-fix 0.542 s, #13970 0.548 s (+1%).
- Variants in different classes have the same instructions and the same
  branch structure. They differ in where the loop lands and in register
  choice; two variants with the hot load at the same address can still fall in
  different classes, so address alone does not predict the class.
- The loop runs about 7 cycles per read and has 6-7 taken branches per
  iteration (loop test, a jump over the inline literal of the safepoint call,
  `blr`, `ret`, the bounds branch to the word path, the jump from the untag to
  the join, the back edge). The cold block of #13970 moved the code and
  changed registers; it added no instruction to the path.
- Hypothesis, not proven (no performance counters on this host:
  `perf_event_paranoid=4`): the loop is limited by taken branches, and how
  many the core handles per cycle depends on placement. It fits the step
  between classes (about one cycle) and the gain from removing two taken
  branches; it does not explain why a cold byte block alone, or a branch-free
  join, gave no consistent gain.

### Options

- (a) Trap code plus signal handler: not built; rejected on robustness. At
  best it reproduces the pre-fix code, and the reshaped reader is already
  0.6% to 20.7% faster than the pre-fix seed on every variant, so it has no
  gap left to recover. The error text needs the index and the length, which a handler cannot find from
  a PC without per-site register maps. The handler would have to coexist with
  the sandbox's and Rust's stack-overflow handler and be ported to FreeBSD and
  macOS.
- (b) Merged check: taken. `normalized_index <u len` replaces
  `0 <= i && i < len` (a length is never negative), and is the direct operand
  of its branch.
- (c) Reader layout: taken. Bounds branch, then the byte-packed flag branch
  with a cold byte load, then the word load falls through; the word-packed
  block of the `[i64]` reader is cold, so the tagged read falls through to the
  join. Hoisting the length out of the loop was not done: the per-iteration
  safepoint call sits between reads.
- (d) Division: the explicit zero test stays on every target. aarch64 needs
  it (`sdiv` answers 0) and it measures 0.0% on the division loop. x86_64 was
  not measured; a hardware `#DE` would need the handler rejected in (a).

Four forms were built behind a switch and measured on 14 variants: cold byte
block only (no consistent gain), the two-branch bounds test with the unsigned compare
(0.47 s on 8, 0.545 s on 6), the same with a cold word-packed block (0.47 s on
12, 0.545 s on 2), and a branch-free `select` join (no better than the two-branch
form, slower on its own). The third is what landed.

### Result

Base `5fbfb737...cbae45d1a` (release tip `85c36f8efed`, after #13970), new
`6496689c...49aabf32`, 5 alternating pairs, medians:

| workload | base | new | change |
|---|---|---|---|
| nbody, 2 M steps | 1.651 | 1.655 | +0.2% |
| binary_trees, depth 15 | 2.836 | 2.807 | -1.0% |
| `n / i + n % i`, 600 M | 1.933 | 1.933 | 0.0% |
| `[i64]` index loop, 1.2 G reads, the 8 variants of #13970 | 1.906-2.477 | 1.643-2.166 | -12.6% to -24.1% |
| the same against the pre-fix seed `bcd591c1` (3 pairs) | 2.167-2.200 | 1.718-2.164 | -0.6% to -20.7% |
| 32-variant layout sweep, 300 M reads (3 pairs) | 0.478-0.553, mean 0.544 | 0.414-0.545, mean 0.464 | -0.2% to -21.0% |
| `[u64]` loop / `[u32]` loop / word-packed `[i64]` loop | 0.621 / 0.947 / 0.546 | 0.499 / 0.932 / 0.545 | -19.6% / -1.6% / -0.2% |
| `[u32]` loop, 6 layouts (3 pairs) | 0.414-0.469 | 0.402-0.413 | -2.2% to -14.3% |
| word-packed `[i64]` loop, 6 layouts (3 pairs) | 0.469-0.546 | 0.469-0.547 | -13.6% to +0.4% |
| A725 core: 5 `[i64]` variants and 2 `[u32]` (3 pairs) | 1.017-1.232 | 0.844-1.059 | -14.0% to -17.0% |

All rows are aarch64 on this host (X925 unless marked); x86_64 was not
measured.

`brif_word_path` used to carry a note that a separate flag branch made a
`[u32]` loop 2.9x slower (1.87 s -> 5.42 s for 1e9 reads). Its program is not
recorded. The separate flag branch is what this change emits, and no `[u32]`
layout measured here is slower (0.67-0.69 s per 1e9 reads on X925).

The seven cases added to `jit_error_paths_parity.rs` pass before and after:
they pin behaviour at the boundaries the new compare touches. The evidence
for the change is the table.

A single program's time still moves with layout (0.41-0.55 s over the sweep),
so judge this loop on the set of variants, not on one. No `[i64]` or `[u32]`
variant is slower than base; the word-packed loop is within +0.4%.

The reader reshape applies to every lane (AOT included): layout and an
equivalent compare only, same values. Native output is no longer byte-identical
to the previous seed's.

Left open: the safepoint call inside the loop goes through an inline literal
(`ldr; b; .quad; blr`), two taken branches per iteration plus the call; the
generic `rt_array_get` reader reaches its word load through a taken branch.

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
