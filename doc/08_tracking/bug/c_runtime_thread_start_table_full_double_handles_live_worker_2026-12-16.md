# C runtime spl_thread_start can return handle 0 for a thread that is already running

- **Status:** OPEN (P3)
- **Date:** 2026-12-16
- **Severity:** P3
- **Component:** `src/runtime/runtime_thread.c` (`spl_thread_start`, `alloc_handle`)

## Symptom (by inspection, not reproduced)

`spl_thread_start` (`runtime_thread.c:1060-1078`) creates the pthread/Win32 thread
first and only then calls `alloc_handle(HANDLE_THREAD, td)`. `alloc_handle`
(`:185-199`) returns 0 when the 4096-slot handle table is full. The caller then sees
handle 0 ("spawn rejected") although the worker is live and owns `td`. A caller
that falls back to inline handling (see
`http_server_spawn_reject_handle_zero_drops_connections_2026-12-16`) would handle
the same work twice, and the thread data is never joined or freed through a handle.

## Fix direction

Reserve the handle slot before `pthread_create`/`CreateThread`, and release it
(and free `td`) when thread creation fails.
