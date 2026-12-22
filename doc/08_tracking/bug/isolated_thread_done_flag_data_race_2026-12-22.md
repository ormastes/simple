# Data race on the isolated-thread done flag

Status: closed (fixed in both owners; verified 2026-12-22 in Wave 3 Lane 15). Linux aarch64, clang 23.1.8, 2026-12-22.

ThreadSanitizer on `rt_thread_owner_contract_selfcheck` (exit 66):

    SUMMARY: ThreadSanitizer: data race src/runtime/runtime_thread.c in rt_thread_is_done

The worker wrapper stores the plain `int done`; `rt_thread_is_done`
(`src/runtime/runtime_thread.c:1136`) loads it with no synchronization. `rt_thread_join` is not affected,
because it reads the result after `pthread_join`. A caller that sees `done == 1`
and then reads memory the worker wrote, without joining, has no ordering guarantee.

Not fixed with the argument work: it needs a release store in both the pthread and
the Windows wrapper and an acquire load that also builds under MSVC, so it is not a
one-line change. The file's `scalar_tls_counter_*` helpers show the pattern.

The same run also reports a race in the selfcheck's own `slow_entry`, which polls a
`volatile` variable. That one is a test defect.

## Fix (2026-12-22, `714aa1d3b0236eadac17c3a318ce33fbe36a11a3`)

- `done` is a release store in both wrappers and an acquire load in
  `rt_thread_is_done`: `__atomic_*` on pthread, `Interlocked*` on Windows, the same
  split `refs` already used. A reader that sees 1 also sees `result` and every
  other write the worker made.
- `joined` had the same defect between handle holders. Two concurrent joins both
  read 0 and both called `pthread_join` on one thread; the new test case deadlocked
  on the old code. It is now an atomic swap, as in the Rust owner: one join waits and
  gets the result, the others return nil at once.
- On Windows `rt_thread_join` closed and cleared `thread` while `rt_thread_id` could
  read it. The handle is now closed when the thread data is freed, so
  `rt_thread_id` keeps answering after a join, as it does on pthread.

| Field | Written by | Ordering |
|---|---|---|
| `result` | worker, before `done` | `done` release/acquire, or the OS join |
| `done` | worker | release/acquire |
| `joined` | handle holders | atomic swap |
| `refs` | both | atomic (already) |
| all others | spawner, before the handle is published | handle-table lock |

## Join against free (`78f5d301cae79fa8a2fa4d2eeeac912805872de0`)

The first fix let a join that lost the swap return at once. `thread_join_by_id` then
frees the handle, and the winning join read `result` from freed memory. Now every
`rt_thread_*` call holds a reference to the thread data, taken under the handle-table
lock and not held across the join. `rt_thread_free` removes the handle from the table
atomically. A handle also carries a generation of its slot: both callers free, and
without it the second free released whichever new thread had taken the slot.

`concurrent_join_then_free` in the selfcheck runs two such callers for 200 rounds while
other threads start. Before: ASan reports heap-use-after-free in `rt_thread_join`, and
without a sanitizer a new thread gets the handle still in use. After: no report.

A caller that arrives after the winner has freed the handle gets 0, not nil, as for any
dead handle.

## Rust owner (`b64e3591af4b9dc4eebef5f72000ec1e995d6b9b`)

The Rust owner had no race on `done`, but its handle was the address of a box, so a free
during a join, a second free or any use of a stale handle touched freed memory. Handles
are now thread ids that are never reused, looked up in a table; each call holds a
reference to the entry. Limited threads share the table, because callers join them with
`rt_thread_join`. `rt_thread_is_done` now answers 0 while another thread joins a worker
that still runs, as in C; it used to answer 1.

A limited worker that panics now records `was_killed` and its violation whichever
function joins it (`ce1e7f1b359b0a975e3f6a7d23ae606157683354`). Before, `rt_thread_join` left them unset.
`either_join_records_a_limit_violation` covers both, with a handle built by hand around a
panicking thread: a real worker's panic aborts the process at its `extern "C"` boundary
and never reaches a join.

The Rust results here were measured on the commits before the rebase, with identical
patches.

`executor_handle_tests.rs`: the old code failed both tests it can build (2 of 2), by a
signal or because a stale handle named a new thread; 3 of 3 pass now. A dead handle
joins as nil in Rust and as 0 in C.

**Evidence** (Linux aarch64, clang 23.1.8; `rt_thread_owner_contract_selfcheck`):

| Run | Before | After |
|---|---|---|
| TSan | 10 race reports, exit 66 | 0 reports, 20 of 20 runs |
| no sanitizer | deadlock in the concurrent-join case | 200 of 200 runs pass (repeated for the join/free fix) |
| ASan (leak check off) | not run to completion | 20 of 20 runs pass |

"Before" is the new test linked with the old `runtime_thread.c`. The `slow_entry`
poll in the test, a race of its own, is atomic now.

**Not verified:** the Windows path was compiled against llvm-mingw headers (x86_64 and
aarch64, no warnings) but not run. No macOS, FreeBSD, x86_64 Linux or board run.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (`rc=0`).
- `sh scripts/check/check-rt-thread-owner-contract.shs`: PASS (`rt_thread_owner_contract_selfcheck: ok`, 45 core-C objects linked).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl`: 3/3 PASS.
- `test/01_unit/runtime/isolated_thread_done_flag_sync_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
