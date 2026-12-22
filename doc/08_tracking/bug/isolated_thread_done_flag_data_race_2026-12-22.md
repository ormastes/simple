# Data race on the isolated-thread done flag

Status: open (P3). C owner only. Linux aarch64, clang 23.1.8, 2026-12-22.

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
