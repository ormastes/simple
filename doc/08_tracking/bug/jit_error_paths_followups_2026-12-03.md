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
  `0 <= i && i < len`, and is the direct operand of its branch. It is sound
  only for a real array: a typed reader can be handed any value through an
  untyped caller, and a boxed wide integer or float has a negative word where
  an array has its length. So the reader first tests the heap tag, then one
  16-bit header load against "object type Array, byte-packed bit clear". That
  one compare replaces the separate byte-packed test and also closes crashes
  the readers already had (a text receiver on every reader; nil or a plain int
  on the `[u32]`/`[u64]` readers, which had no tag test).
- (c) Reader layout: taken. Heap tag, header, bounds: three branches, none
  taken, then the word load by fallthrough. Everything else (byte-packed
  array, receiver that is not an array, out of range) is cold. The
  word-packed block of the `[i64]` reader is cold, so the tagged read falls
  through to the join. Hoisting the length out of the loop was not done: the
  per-iteration safepoint call sits between reads.
- (d) Division: the explicit zero test stays on every target. aarch64 needs
  it (`sdiv` answers 0) and it measures 0.0% on the division loop. x86_64 was
  not measured; a hardware `#DE` would need the handler rejected in (a).

Four forms were built behind a switch and measured on 14 variants: cold byte
block only (no consistent gain), the two-branch bounds test with the unsigned compare
(0.47 s on 8, 0.545 s on 6), the same with a cold word-packed block (0.47 s on
12, 0.545 s on 2), and a branch-free `select` join (no better than the two-branch
form, slower on its own). The third, with the header test of (b) in place of
its flag branch, is what landed.

### Result

Base `5fbfb737...cbae45d1a` (release tip `85c36f8efed`, after #13970), new
`4d51cb81...ba409c59` (this change on the same tip). aarch64, one idle X925
core unless marked, user-CPU seconds, medians; x86_64 was not measured.

| workload | pairs | base | new | change |
|---|---|---|---|---|
| nbody, 2 M steps | 5 | 1.659 | 1.638 | -1.3% |
| binary_trees, depth 15 | 5 | 2.749 | 2.798 | +1.8% |
| `n / i + n % i`, 600 M | 5 | 1.935 | 1.935 | 0.0% |
| `[i64]` index loop, 1.2 G reads, the 8 variants of #13970 | 5 | 1.899-2.479 | 1.860-2.170 | -2.0% to -24.8% |
| the same against the pre-fix seed `bcd591c1` | 3 | 2.167-2.201 | 1.860-2.168 | -0.4% to -15.1% |
| `[i64]` 32-variant layout sweep, 300 M reads | 3 | 0.482-0.561, mean 0.545 | 0.431-0.546, mean 0.476 | -0.2% to -20.9% |
| `[u64]` loop | 5 | 0.622 | 0.558 | -10.3% |
| `[u32]` loop, 6 layouts | 5 | 0.416-0.470 | 0.406-0.470 | -7.9% to +6.4% |
| word-packed `[i64]` loop, 6 layouts | 5 | 0.466-0.548 | 0.468-0.546 | -14.4% to +16.2% |
| A725 core: 5 `[i64]` variants, 2 `[u32]` | 3 | 1.016-1.232 | 0.930-1.080 | -8.3% to -19.5% |

binary_trees moved -1.0% and +1.8% in two runs of the same comparison; its
runs spread 2.68-2.93 s.

No `[i64]` variant is slower than base. Two things are not uniformly better:

- `[u32]`: two of six layouts are 5-6% slower, two are 2-8% faster, the mean
  is unchanged. The `[u32]`/`[u64]` readers gained the heap-tag branch they
  lacked (they crashed on nil or a plain int).
- Word-packed `[i64]` (an array after a wide store): one of six layouts is 16%
  slower, three are 13-14% faster. Its block is now out of line.

A single program's time still moves with layout (0.43-0.55 s over the sweep),
so judge these loops on a set of variants, not on one.

`brif_word_path` used to carry a note that a separate flag branch made a
`[u32]` loop 2.9x slower (1.87 s -> 5.42 s for 1e9 reads). Its program is not
recorded and nothing measured here comes near that.

The reader reshape applies to every lane (AOT included). Values are unchanged
for arrays. For a receiver that is not an array the JIT now reports and exits
1 on every typed word reader, and a native binary yields 0 where it used to
crash on the wide-integer, float, nil and text receivers. The JIT message is
the out-of-bounds one (`length is 0`), not the interpreter's
`cannot index value of type ..`; a text receiver is indexed by the
interpreter and stops the JIT. Native output is no longer byte-identical to
the previous seed's. No bootstrap was run.

Tests added to `jit_error_paths_parity.rs` (36 in all): the boundaries of all
three readers, signed and unsigned index; six kinds of receiver that are not
arrays on each reader; a native build over the same inputs. The receiver cases
on `[u32]`/`[u64]` with nil or an int, the text cases and the native case fail
on base (crash); the boundary cases pass before and after.

Left open: the safepoint call inside the loop goes through an inline literal
(`ldr; b; .quad; blr`), two taken branches per iteration plus the call; the
generic `rt_array_get` reader reaches its word load through a taken branch.

### 1a. FIXED: `[u32]` / `[u64]` reads with an unsigned index were 3-4% slower

Filed 2026-12-03 after the review of #14010. The fix above gave the
`[u32]`/`[u64]` readers a heap-tag test and a header test they did not have
(they crashed on nil, an int or a text receiver). Those are two more
never-taken branches on a path that had one.

aarch64, one idle X925 core, user-CPU seconds for 300 M reads, medians of 5
alternating pairs, six layouts per shape. Base `5fbfb737` (release tip before
#14010), new `4d51cb81` (#14010 as merged).

| loop shape | base | new | per layout | mean |
|---|---|---|---|---|
| `[u32]`, unsigned index | 0.404-0.415 | 0.402-0.468 | -1.0% to +15.0% | +3.7% |
| `[u64]`, unsigned index | 0.481-0.552 | 0.486-0.547 | -6.4% to +13.5% | +2.7% |
| `[u32]`, signed index, array passed in | 0.412-0.469 | 0.406-0.469 | -8.1% to +6.1% | +0.5% |
| `[u32]`, signed index, array built in the function | 0.429-0.469 | 0.406-0.469 | -13.2% to +5.2% | -6.0% |
| `[u64]`, signed index, array built in the function | 0.601-0.621 | 0.539-0.558 | -10.5% to -7.3% | -9.3% |

The unsigned-index `[u32]` loop is over the 3% bar on the mean: four layouts
are within 1%, two are +9% and +15%. With a signed index the readers are level
or faster. The reviewer's figures (unsigned `[u32]` +14%, local `[u32]` +6%)
are single layouts inside these ranges.

Tried, about one hour, neither kept:

- **Heap tag without a branch** (`7f69d11a`): read the header through
  `select(is_heap, array, zeroed stack word)`, so one branch covers tag and
  header. Slower: over 18 `[u32]` layouts the mean rose about 5% against base
  and three of six unsigned layouts went to 0.468 s.
- **Safepoint call without its inline literal** (`316b9adc`): call
  `rt_pool_safepoint` through a constant address, which removes the jump over
  the literal, one taken branch per iteration. No gain: mean within 1% of
  #14010 over the same 18 layouts.

What this says about the cause given above: the merged `[u32]` reader has no
taken branch at all (disassembly: tag, header, bounds, load, untag, fall
through), and removing one more taken branch from the loop changed nothing.
So "limited by taken branches" does not hold for this loop at 0.40 s; what
separates the 0.40, 0.43, 0.47 and 0.55 s classes is still not known, and
without performance counters (`perf_event_paranoid=4`) it cannot be read off.

Next step that would move every loop rather than one layout: the loop body is
mostly the safepoint call (`blr`, a thread-local load, `ret`). Test the pool
worker flag once per function activation and skip the per-iteration call when
it is clear. That needs a new runtime entry on both lanes and is its own
change. Hoisting the tag and header tests out of the loop needs a
loop-invariance pass in MIR lowering, which the seed does not have for these
readers.

#### Fix: the back-edge safepoint is tested once per activation

Branch `work/jit-safepoint-hoist-20261203`. The guard stays; the loop overhead
around it went. Every loop back edge called `rt_pool_safepoint`, which on a
thread that is not a pool worker is a thread-local load and a return. An
ordinary JIT run now calls the new `rt_pool_worker_active()` once at the top
of the function's entry block and, on each back edge, tests that value and
calls the safepoint only when it is set (a cold block).

Why once per activation is enough: `g_pool_worker_tls` is written in exactly
one place per C lane (`rt_pool_worker_main`, before the worker's first task)
and never cleared, so a thread's answer cannot change, and an activation runs
on one thread. A long loop in `main` while a pool spins up is not affected:
`main`'s thread never becomes a worker, and its safepoint call was already a
no-op. The safepoint is a pool yield (blocked-worker accounting, compensation
worker, `sched_yield`), not a GC poll.

Scope: ordinary JIT only (not AOT objects, sandboxed modules, which drop the
safepoint, or the FAM ABI). Both calls go through the runtime's address as a
constant, so no object file gains an import of the new entry; the other
runtimes that define `rt_pool_safepoint` (SimpleOS, the freestanding kernels)
need no twin. `rt_pool_worker_active` is defined in `runtime_pool.c` (the
seed's lane) and `runtime_thread.c`.

aarch64, one idle X925 core, user-CPU seconds, medians of alternating pairs.
Base `4d51cb81` (#14010 as merged), new `8b0abf78`.

| workload | pairs | base | new | change |
|---|---|---|---|---|
| `[i64]` index loop, 1.2 G reads, the 8 variants of #13970 | 5 | 1.860-2.168 | 1.026-1.396 | -24.9% to -47.1% |
| `[i64]` 32-variant layout sweep, 300 M reads | 3 | 0.433-0.546 | 0.277-0.321 | -28.6% to -44.1% |
| `[u32]`, unsigned index, 6 layouts | 5 | 0.398-0.468 | 0.240-0.276 | -30.8% to -47.4% |
| `[u32]`, signed index, 12 layouts | 5 | 0.407-0.470 | 0.237-0.279 | -32.5% to -49.3% |
| `[u64]`, unsigned index, 6 layouts | 5 | 0.486-0.546 | 0.375-0.397 | -22.8% to -29.9% |
| `[u64]`, signed index, 6 layouts | 5 | 0.539-0.559 | 0.389-0.433 | -21.6% to -30.3% |
| `n / i + n % i`, 600 M | 5 | 1.933 | 1.878 | -2.8% |
| nbody, 2 M steps | 10 | 1.641 | 1.618 | -1.4% |
| binary_trees, depth 15 | 10 | 2.681 | 2.678 | -0.1% |

Every `[u32]`/`[u64]` layout is now 20% or more below the pre-#14010 base
(0.404-0.415 s for unsigned `[u32]`), which closes this item. A function with
a loop pays one extra call per activation; binary_trees, which is all short
activations, is the workload to watch for that (+2.0% at 5 pairs, -0.1% at
10; its runs spread 2.61-2.73 s).

Tests: `driver/tests/jit_pool_safepoint.rs` runs
`test/fixtures/concurrency/multicore_green_spin_safepoint_fixture.spl` on the
JIT: two workers that only spin saturate a pool of two, and a third task must
finish while they spin, which only the back-edge safepoint allows.
MUTATION_NOTE `src/runtime/test/rt_pool_characterization_selfcheck.c`
checks on both C lanes that `rt_pool_worker_active()` is 0 off the pool and 1
inside a task.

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
