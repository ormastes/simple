# Follow-ups to the seed JIT error-path parity fix

- **Filed:** 2026-12-03
- **Severity:** P2
- **Status:** CLOSED (all 15 items resolved or verified as intended; Linux ARM64 verified 2026-12-13; see § 16)
- **Parent:** `doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md`
  (fixed by PR #13970; independent review verdict LAND-WITH-FOLLOWUP).
- **Affects:** seed Cranelift JIT lane; items 5 and 6 touch every lane.
- **Items 2-7:** resolved on `work/jit-robust-followups-20261203` (PR #14018).
- **Item 1:** resolved on `work/jit-trap-perf-20261203` (PR #14010; § 1).
- **Item 5 (bootstrap half):** verified on a Stage 3-compiled binary
  2026-12-08 (unsanctioned self-build, no receipt; see § 5).
- **Item 8:** resolved on `work/jit-pattern-heap-len-20261203` (PR #14043).
- **Item 11:** resolved on `work/jit-divergences-r2-20261203` (PR #14055).
- **Items 9, 10, 12, 15** (and the item 11 irrefutable array destructuring
  note): resolved on `work/jit-followups-20261203` (PR #14102).
- **Items 13-14:** resolved (see § 13 and § 14; earlier header text saying
  they stayed open was stale).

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

aarch64, X925 core 19 (`taskset -c 19`), user-CPU seconds, medians of 5
alternating base/new pairs. Programs: `[i64]` = `idx4x.spl` (1.2 G reads);
`[u32]`/`[u64]` = the `u32ux_*`/`u64ux_*` layout variants (unsigned `u64`
index, 300 M reads); nbody 2 M steps; binary_trees depth 15.

- base: `origin/release/1.0.0` `df8fade8082`, seed sha256
  `276514ecc112b4fb8ef01b44d1a924be27a236712324c873b0c898c9785128ed`
- new: that tip plus this change (merge `28a62fc879d`), seed sha256
  `ce8f354b14ef8cb202ae87f3dba0a0a8ba04266a51e5cc36c3206cc2592554e0`

| workload | pairs | base | new | change |
|---|---|---|---|---|
| `[i64]` index loop | 5 | 2.167 | 1.147 | -47.1% |
| `[u32]`, unsigned index, 6 layouts | 5 | 0.392-0.468 | 0.240-0.276 | -38.3% to -47.9% |
| `[u64]`, unsigned index, 6 layouts | 5 | 0.482-0.546 | 0.376-0.398 | -22.0% to -29.7% |
| nbody, 2 M steps | 5 | 1.639 | 1.626 | -0.8% |
| binary_trees, depth 15 | 5 | 2.551 | 2.659 | +4.2% |
| binary_trees, depth 15, second run | 10 | 2.789 | 2.771 | -0.7% |

Every `[u32]`/`[u64]` layout is now 20% or more below the base, which
includes #14033, and that closes this item. A function with a loop pays one
extra call per activation. binary_trees is the workload to watch for that,
but its hot functions (`make_tree`, `item_check`) have no loop, and its runs
spread 2.38-2.94 s. The +4.2% at 5 pairs and -0.7% at 10 pairs are within
that spread.

Tests:

- `driver/tests/jit_pool_safepoint.rs` runs
  `test/fixtures/concurrency/multicore_green_spin_safepoint_fixture.spl` on
  the JIT. Two workers that only spin saturate a pool of two, and a third
  task must finish while they spin, which only the back-edge safepoint
  allows.
- Mutation proof, 10 runs each: a seed whose `compile_jit_safepoint` emits
  nothing exits 72 with `quick_done_while_spinning=false` every time. The new
  seed and the base seed both exit 0 with `true` every time.
- `src/runtime/test/rt_pool_characterization_selfcheck.c` (`case
  worker_active`) checks, on both C lanes, that `rt_pool_worker_active()` is 0
  off the pool and 1 inside a task. With the function made to return 0, the
  case fails on both lanes (`11 != 1`, `12 != 2`).
- Suites on the new seed: `interpreter_jit` 119/119, `jit_error_paths_parity`
  59/59, `jit_pool_safepoint` 1/1, and `simple-compiler --lib codegen`
  1139 passed. Two tests fail on the base seed `df8fade8082` too, so this
  change does not cause them:
  `jit_extern_native_link_tests::seed5f_generic_collect_and_default_jit_matches_interpreter`
  (unresolved `array_dot_from_iter`) and
  `native_untyped_packed_index_parity::native_raw_deflate_of_multiple_of_eight_bytes_matches_interpreter`.
- Found while measuring, not caused by this change, filed separately:
  `doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md`.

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
plain assignment, the array as an argument of a function that may change it, a
closure capturing it. The copy
is freed where the loop exits and on a `return` out of the body, whether it
leaves a function, a lambda body or an inlined BDD example. A body that
only reads the array (`xs[i]`, `xs.len()`, a nested `for y in xs`, a call to a
function that only reads that parameter: `compute_read_only_params`) or never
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

Review round (#14018): an argument handed to any callee counted as a change,
so a loop that passed its array to a reader and left by `break` copied the
whole array each time: 1M elements, 2000 loop entries, 0.21 s -> 0.89 s. A
callee that only reads the parameter no longer triggers the copy (a summary
over `BorrowSummary`, greatest fixpoint so recursion and reader-to-reader
calls qualify): 0.05 s on both seeds (min of four; the first base run was
0.22 s cold). The shortcut needs a local place and only scalar co-arguments:
a closure or an object handed along can carry a second route to the array,
so the callee's other parameters must be declared scalars
(`for_loop_over_a_local_a_callee_shrinks_through_an_object_sees_the_entry_contents`),
and a callee can change a global,
or a field of an object it is also given, by another route
(`for_loop_over_a_global_a_reader_callee_shrinks_sees_the_entry_contents`).
Methods and callees outside the summary still count as a
change.

Not covered, stated:

- A change that reaches the array through another name: a callee given the
  owning object while `self.items` is iterated, an alias. The loop still
  walks the live array there.
- An iterable that is not statically an array (an untyped parameter).
- AOT lowering (seed `native-build`, every bootstrap stage) is unchanged: it
  has no release for the copy. The pure-Simple native lane is unchanged too.

Tests: `driver/tests/jit_error_paths_parity.rs` (`for_loop_*`, six programs:
pop, push, overwrite, `[u8]`/`[f64]`/`[u64]`/text, field place, callee,
nesting, `break`, `return`), `mir/lower/tests/for_entry_snapshot_tests.rs`
(19 MIR-shape pins, AOT included).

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

Consequence, found in review and fixed in the same PR
(`doc/08_tracking/bug/jit_tuple_pattern_no_arity_test_2026-12-03.md`): a tuple
pattern carried no arity test, so a pattern longer than the tuple read past
its end and now stopped with the tuple error (`case (x, y, 0)` on a typed
2-tuple went from `pair` to exit 1). Tuple patterns now test the arity first
and fall to the next arm; that part is HIR lowering and is shared by every
lane. `val (a, b, c) = two_tuple` has no arm to fall to and is an error on
both engines (it bound nil on the JIT).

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

**Full-bootstrap half verified 2026-12-08 on a Stage 3-compiled binary.**
The Stage 3 compiler is an unsanctioned direct self-build with no receipt:
the admitted Stage 2 of pin `35861602ee8f` replayed the official Stage 3
argv/env, producing `/home/yoon/dev/stage3-direct-20261208/simple` (sha256
`6d4214e8b462d5c7ebe62fb60eb6cd6dc260cfb750ec54e687cf0fee1bcfd49d`; details
and caveats in the perf report § 6 item 4). It native-built the probes in
`/home/yoon/dev/stage3-verify-20261207/probes` (backend `llvm`,
`--runtime-bundle core-c-bootstrap`, expected output frozen before the run);
`run.shs` printed:

    PASS — 17 checked (compiler sha256=6d4214e8b462d5c7 backend=llvm; text divergence (twin text, not interpreter text): l02_unwrap_none l03_unwrap_nil_text; gap probes (not counted): g01_index_oob=FAIL g02_div_zero=FAIL)

- **`!`:** a Stage 3-compiled program takes the pure-Simple twin's `Unwrap`
  arm (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`), not the
  seed's lowering. On `None` and on a nil `text?` it exits 1 after `start`
  with ``panic: called `!` force-unwrap on a nil Option``; the interpreter
  prints `force unwrap failed: expected Some or Ok, got Option::None`, so
  the exit codes match and the texts do not (row 1101, fixed on
  `release/1.0.0` by `#15360` after this pin). A present `!` prints
  `4 5 x 0.5 1.5`.
- **`assert` / `panic`:** `panic: assertion failed` and `panic: boom`, exit 1.
- **Runtime symbols through `extern fn` (r01-r07):** kind 5 exits 1 with
  `assertion failed: Assertion violation in function 'main': contract
  condition failed`; kind 0 exits 1 without the prefix; `_msg` appends
  ` (why)` (the C runtime's wording; the interpreter puts the message
  before `(contract condition failed)`); a passing check returns;
  `rt_trap_div_zero` (div) and `rt_trap_index_oob` exit 1 with the text
  the interpreter prints for `a / 0` and `xs[7]`, and the mod trap exits 1
  with `error: semantic: modulo by zero` (the probe checks only
  `modulo by zero`). This is the
  fork harness above, now on a bootstrap-built binary.
- **Gaps at this pin (not counted):** native `xs[7]` exits 1 with
  `PANIC: bounds_check intrinsic index=7 len=3` (row 1100) and native
  `a / 0` prints `0` and exits 0 (row 1099). Both are fixed on
  `release/1.0.0` (`#15360`, `#15365`) after this pin; native confirmation
  needs a compiler built from a tip that has them. The parent bug's
  "out-of-bounds reads in native-built binaries still yield nil/0" is stale
  for the out-of-bounds half.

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

## 8. Array and tuple patterns: three JIT-vs-interpreter divergences

Found after #14018, all present on its base. Each case below printed the
first value on the JIT and the second on the interpreter.

- (a) `case [x]` / `case [x, y]` on a heap value that is not an array (text,
  dict, tuple, object, enum, `Some`): `arr1`/`arr2` vs `other`. `case []`
  matched an empty text or dict. The inlined `rt_array_len` loads the word at
  offset 8 of any heap object and takes it for a length.
- (b) `fn tt(t: text)` with `case (x, y)`, `case [x, y]`, `case "ab"` on
  `"ab"`: `arr2` vs `ab`. Same cause.
- (c) A nil subject declared `(T, T)?` matched `case (a, b)` (`pair` vs
  `none`), and a nil `[i64]?` matched `case []`. The optional layer is
  stripped before the declared shape is read, so no test was emitted.

**Fixed** in `sequence_condition_typed` (hir/lower/expr/control.rs), every lane:

- An array pattern on a subject not declared an array is
  `rt_value_is_array(v) and rt_array_len(v) == n`. `rt_value_is_array` is new,
  in both runtimes: the Rust one is the validated header check
  `rt_array_len_safe` uses; the C one is `rt_core_as_registered_array` minus
  arrays flagged `RT_CORE_ARRAY_FLAG_TUPLE` (a C-runtime tuple is an array, so
  `[x, y]` matched `(1, 2)` in a native build). It replaces the four
  `rt_value_is_nil/int/float/bool` calls, so this path makes one call where it
  made four.
- A subject declared `text` makes a tuple or array pattern `false` at compile
  time.
- A subject whose declared type has an optional layer over an array or a
  tuple gets `not rt_value_is_nil(v)` in front of the shape test.

A subject declared as an array keeps the inlined length test alone, and a
tuple of the pattern's arity has no test; pinned by
`sequence_patterns_on_declared_sequences_add_no_runtime_probe`
(hir/lower/tests/control_flow_tests.rs).

Tests (`driver/tests/jit_error_paths_parity.rs`, red before the fix):
`array_pattern_on_a_non_array_heap_value_falls_through`,
`empty_and_rest_array_patterns_on_non_array_heap_values_fall_through`,
`sequence_patterns_on_a_text_subject_fall_through`,
`sequence_pattern_on_a_nil_optional_subject_falls_through`; native:
`native_array_patterns_on_untyped_subjects_match_arrays_only`.

Not changed, stated:

- A `[u8]` array through an untyped parameter matches `[x, y]` on the JIT; the
  interpreter answers `other` (its byte array is not an array value there).
  Present on base too. The interpreter is the wrong side: item 12.
- Returning `(n, n + 1)` from a `-> (i64, i64)?` function: the interpreter
  does not match it against `case (a, b)` (it takes `case _`); the JIT does.
  An Optional representation difference, outside this record.
- A native build refuses a `match` on an untyped parameter
  (`[PatternMatch]` requires the interpreter), and on a `text` subject with an
  array arm.

## 9. FIXED: a closure mutates the iterated array without the body naming it

Item 2's snapshot is taken only when the loop body may change the iterated
place through its name. A closure created before the loop that captured the
array and changes it, called from the body without the body naming the array
(`f()` where `f = \: xs.pop()`), is not seen: the JIT walks the live array and
stops with `array index out of bounds: index is 3 but length is 3` (exit 1)
where the interpreter iterates the entry contents and prints 21 (measured on
this branch, 6 elements, one `pop` per iteration). The case where the closure is handed to a callee together
with the array is covered
(`for_loop_over_a_local_a_callee_shrinks_through_a_closure_sees_the_entry_contents`).

**Fixed (JIT lane, branch `work/jit-followups-20261203`):**
`stmts_may_change_place_with_captures` / `expr_may_change_place`
(`mir/lower/array_move.rs`, `mir/lower/lowering_stmt.rs`) now treat any
indirect/closure call (`!matches!(func.kind, HirExprKind::Global(_))`), any
`Global` call taking a non-primitive argument (`apply(f)`), and any `Global`
call when `place`'s root local is in `ArrayMoveSites::captured_locals` (or
when `place` is a `Global`) as potentially mutating the iterated array.
Tests: `for_loop_over_an_array_mutated_by_closure_without_naming_array_sees_entry_contents`
(`driver/tests/jit_error_paths_parity.rs`),
`body_that_calls_a_closure_walks_a_released_copy`
(`mir/lower/tests/for_entry_snapshot_tests.rs`).

## 10. FIXED: `self.items` changed through a method on `self`

`for x in self.items:` with a body that calls a method on `self` which
changes `self.items` (`self.drop_last()`): the body never names
`self.items` as a changed place, so no snapshot is taken and the JIT walks the
live array (item 2, "Not covered"). Measured on this branch with a `Bag` of
six items and `me drop_last(): self.items.pop()`: the interpreter prints 21,
the JIT stops with `array index out of bounds: index is 3 but length is 3`
(exit 1).

**Fixed (JIT lane, branch `work/jit-followups-20261203`):**
`expr_may_change_place` and `expr_mentions_place` (`mir/lower/array_move.rs`)
now track ancestor prefixes (`is_place_prefix`, `place_owner_has_type`) so a
`MethodCall` on `self` or an owner alias (`self.drop_last()`, `alias.drop_last()`),
a `Call` passing `self` (`drop_bag(self)`), or an assignment to `self`
triggers the entry snapshot while reading a sibling field (`h.n`) or calling
a read-only array method (`h.xs.len()`) stays in place.
Tests: `for_loop_over_self_items_mutated_by_method_sees_entry_contents`
(`driver/tests/jit_error_paths_parity.rs`),
`body_that_calls_a_method_on_owner_walks_a_released_copy`
(`mir/lower/tests/for_entry_snapshot_tests.rs`).

## 11. FIXED: a length-2 array matched `case (a, b)` on the JIT

`sequence_condition_typed` (hir/lower/expr/control.rs) tested a tuple pattern
on a subject not declared as a tuple of its arity with
`rt_tuple_len(v) == n or rt_array_len_safe(v) == n`. The second reader made a
length-2 array, declared `[i64]` or untyped, match `case (a, b)`; the
interpreter's `match_sequence_pattern` takes only `Value::Tuple` and goes on to
`case [a, b]` (`tup2` vs `arr2`). The same held for `if val (a, b) = xs`. On a
native build `rt_tuple_len` alone was enough to match: the C runtime keeps a
tuple as an array flagged `RT_CORE_ARRAY_FLAG_TUPLE`, and its `rt_tuple_len`
answers the length of every registered array (`V([1, 2])` matched `V((a, b))`).

**Fixed** (branch `work/jit-divergences-r2-20261203`), every lane:

- A subject declared as an array makes a tuple pattern `false` at compile
  time, as a `text` subject already did.
- Any other subject not declared as a tuple of the pattern's arity is
  `rt_tuple_len(v) == n and not rt_value_is_array(v)`. The second call runs
  only when the length matches; it is false for every tuple (Rust) and for a
  flagged tuple (C, #14043), so it removes plain arrays on the native lane.
  `rt_tuple_len` in C is unchanged: `system_env_core.spl` and `enum_wire.spl`
  call it.
- A subject declared as a tuple of the pattern's arity still has no test.

Checked unchanged on the JIT: dict entries (`for p in d`) and `enumerate()`
pairs are runtime tuples (`rt_tuple_len` 2) and still match `case (k, v)`.

Tests, red before the fix: `tuple_pattern_matches_only_a_tuple` (parity),
`native_tuple_pattern_matches_only_a_tuple`,
`tuple_patterns_match_only_tuples` (HIR shape,
hir/lower/tests/control_flow_tests.rs).

Not changed, stated: `val (a, b) = xs` and `for (c, d) in [[3, 4]]` over
arrays bind on the interpreter (3, 7) and give `0.0` and `0` on the JIT. They
are irrefutable bindings and do not go through this condition; separate
divergence, not fixed here. **Update (`work/jit-followups-20261203`):** fixed
in `hir/lower/stmt_lowering.rs` (`sequence_destructure_element_ty`) by
resolving `HirType::Array` and `HirType::LabeledTuple` element types in
`lower_tuple_destructuring` and `Node::For` instead of falling back to
`TypeId::ANY`. Test: `irrefutable_tuple_destructuring_over_arrays_matches_on_both_engines`.

## 12. FIXED: a `[u8]` array does not match an array pattern

`case [x, y]` on a `[u8]` value answers `other` on the interpreter, for an
untyped subject and for one declared `[u8]`; the JIT matches it (`arr2`). The
JIT is right: `[u8]` is an array type (doc/07_guide/language/type_system.md,
`val bytes: [u8] = [0, 1, 2]`), and `[f64]`, `[u32]` and text arrays match on
both engines. Cause: the interpreter keeps a byte array as
`Value::ByteArray` / `Value::FrozenByteArray` (value.rs), and
`match_sequence_pattern` (interpreter_patterns.rs:105) accepts only
`Value::Array`. The binding half (`bind_sequence_pattern`,
interpreter_helpers/patterns.rs) needs the same case. The JIT is not changed.
`val [p, q] = bs` over a `[u8]` fails on both engines (`variable p not found`
on the interpreter, an unresolved `p` in JIT codegen); separate.

**Fixed (branch `work/jit-followups-20261203`):**
- Interpreter: `match_sequence_pattern` (`interpreter_patterns.rs`),
  `bind_sequence_pattern` (`interpreter_helpers/collections.rs`), and
  `bind_pattern_value` / `for_loop_tuple_elements`
  (`interpreter_helpers/patterns.rs`) now handle `Value::FrozenArray`,
  `Value::ByteArray`, and `Value::FrozenByteArray`.
- Both engines (`val [p, q] = bs` and typed `[u8]` literal sub-patterns):
  `Node::Let` and `Node::For` in `hir/lower/stmt_lowering.rs` now lower
  `Pattern::Array` destructuring alongside `Pattern::Tuple`, and
  `sequence_condition_typed` (`hir/lower/expr/control.rs`) stamps each
  element slot's resolved type onto `elem_expr.ty` so `case [1, 2]:` on `[u8]`
  compares raw `u8` elements accurately on the JIT.
Test: `u8_array_patterns_and_let_destructuring_match_on_both_engines`
(`driver/tests/jit_error_paths_parity.rs`).

## 13. FIXED (native): an untyped call between two lambdas returned its result boxed twice

```simple
val outer = \k:
    val inner = \j:
        var s = 0
        for x in xs:
            s = s + j
        s
    inner(k)
print outer(2)        # xs = [1, 2, 3, 4]
```

The interpreter prints 8. A native build printed 64 (32 on the old base).

**Root cause (the first analysis was wrong about the argument).** The argument
is boxed once. The RESULT was boxed twice: `inner(k)` is an undeclared
`IndirectCall` (`signature_declared: false`), so MIR gave it `return_type: ANY`
and codegen left the callee's tagged answer undecoded. The call expression is
typed with the lambda body type (`i64`), so `outer`'s `Return` took the vreg as
a raw `i64`, and `outer`'s boxed entry boxed the still-tagged word again
(`2 << 3 = 16`, and the loop's 8 became 64). Reduced: `\k: val inner = \j: ...; inner(k)`
printed 16 for 2 even with no loop.

**Fix** (`mir/lower/lowering_expr_call.rs`, indirect-call branch): when the
signature is undeclared, the callee result is `ANY`, and the call expression's
type is a raw scalar, record that scalar as the `IndirectCall::return_type`, so
codegen decodes the result exactly once. Declared (typed) signatures are not
touched, so typed lambda/function calls emit identical code.

Evidence: new test `native_untyped_lambda_call_boxes_argument_once` (failed with
`64`, now `8`); `jit_error_paths_parity` 75/75, `interpreter_jit` 119/119,
`simple-compiler --lib mir::` 955/955.

## 14. FIXED (native only): `f64` accumulator in a lambda printed garbage

The #14055 review's program (recovered from its transcript, `l4_f64`):

```
fn mix():
    val fs = [1.5, 2.5, 3.5]
    val f = \k:
        var s = 0.0
        for v in fs:
            s = s + v * k
        s
    val z: i64 = 42
    val w: text = "hi"
    for q in [1, 2]:
        print q
    print f(2.0)
    print z
    print w
    val r = fs.reduce(0.0, \acc, x: acc + x)
    print r
fn main():
    mix()
```

Expected `1 2 15.0 42 hi 7.5`. The reviewer saw the JIT print `0.0` for
`f(2.0)` on #14055 head and base. On seed `ec01b85fe68` the interpreter and the
JIT both print the right answer (not reproduced there: the JIT lane was fixed
by the lambda slot sharing work); the NATIVE lane (`compile --native`) still
failed: `f(2.0)` printed a denormal and the `reduce` line `<value:0x...>`.

Root cause: `rt_any_add` in the C runtime (`src/runtime/runtime_native.c`) had
no float lane. MIR lowers `ANY + float` (an untyped lambda parameter, and the
`acc + x` of an untyped `reduce` lambda) to `rt_any_add` on two tagged words;
the C version only did string concat or a raw `left + right`, adding the float
tags/payload bits. The Rust runtime's `rt_any_add` and the C `rt_any_sub/mul/
div/mod` (`runtime_any_ops.c`) already had the lane.

Fix: float lane in the C `rt_any_add` (either operand float -> add as f64,
box with `rt_value_float`). Before/after native: `15.0`/`7.5` replace the
garbage; minimal `\k: k + 1.0` with `f(2.0)` gives `3.0`.

Pinned by `f64_lambda_accumulator_reviewer_program_matches_on_both_engines`
and `native_f64_lambda_accumulator_adds_floats_through_any`
(`driver/tests/jit_error_paths_parity.rs`), plus the earlier
`f64_lambda_accumulator_matches_on_both_engines`.

## 15. FIXED: `if val (a, b) = o` with `o` from a `-> (i64, i64)?` function

Reported by the #14055 review: the JIT printed 0 where the interpreter printed
`miss`. Both sides had a bug:
- With `o = pair(3)` (implicit optional return), the interpreter wrapped `(3, 4)`
  in `Option::Some((3, 4))` and `match_sequence_pattern` did not unwrap
  `Option::Some`, so it printed `miss` while the JIT printed `7`.
- With `o = Some((3, 4))` (explicit `Some`), the JIT checked
  `not rt_value_is_nil(o)` and indexed the `Option` enum wrapper directly
  without `rt_unwrap_or_self`, so it printed `0` (and `Option::None` passed the
  nil check) while the interpreter printed `miss`.

**Fixed (both engines, branch `work/jit-followups-20261203`):**
- Interpreter (`interpreter_patterns.rs`): `match_sequence_pattern` peels one
  `Option::Some` layer before matching tuple/array patterns.
- HIR / JIT (`hir/lower/expr/control.rs` `sequence_condition_typed` and
  `collect_pattern_bindings`; `hir/lower/stmt_lowering.rs` `bind_sequence`):
  optional and `any` sequence subjects guard presence with `rt_is_some`
  (rejecting both `nil` and `Option::None`), unwrap one optional layer with
  `rt_unwrap_or_self`, and propagate the inner tuple/array element types to
  the bound variables.
Test: `if_val_and_match_tuple_on_optional_pair_matches_on_both_engines`
(`driver/tests/jit_error_paths_parity.rs`).

## 16. Closure verification (2026-12-12, `work/subsystem1-jit-followups-20261212`)

All 15 items are resolved on `release/1.0.0` (PRs #13970, #14010, #14018,
#14043, #14055, #14102, plus the item 5 Stage-3 check on 2026-12-08); the
header's "Item 1 stays open" / "Items 13-14 stay open" notes were stale.

Receipts on `02d80ac3b51` (Windows x86-64, seed `--profile bootstrap`
`simple.exe`, interpreter vs `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1
SIMPLE_JIT_STRICT_ALL=1`):
- `test/01_unit/compiler/jit_parity/jit_error_paths_repro_spec.spl`: 1/1 PASS.
- `test/01_unit/compiler/jit_parity/jit_error_paths_prevention_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit_parity/jit_error_paths_followups_spec.spl` (new):
  4/4 PASS on both engines (positive/negative runtime tuple OOB exit 1,
  direct and closure-shrunk `for` entry snapshot sum 21, non-array heap
  sequence patterns fall through, nested untyped lambda `NESTED:8`, untyped
  `f64` accumulator `F64:15.0:7.5`).
- `cargo test -p simple-driver --test jit_error_paths_parity`: compiles
  cleanly (`rc=0`); the Rust file is `#![cfg(target_os = "linux")]` and was
  verified 98/98 on linux-aarch64 in `goal-a3-a1-v1`.
- `sh scripts/check/check-bug-status-consistency.shs`: PASS (3148 docs, 0
  disagreements).

close_evidence reproducer=test/01_unit/compiler/jit_parity/jit_error_paths_repro_spec.spl prevention=test/01_unit/compiler/jit_parity/jit_error_paths_followups_spec.spl
