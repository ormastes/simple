# C runtime spl_thread_start can return handle 0 for a thread that is already running

- **Status:** CLOSED
- **Date:** 2026-12-16
- **Fixed:** 2026-12-17 (`2dea4d8b2d5f55b88e58bee8fa393c1895cde431`)
- **Severity:** P3
- **Component:** `src/runtime/runtime_thread.c` (`spl_thread_start`, `reserve_handle`, `publish_handle`, `cancel_reserved_handle`, `free_handle`)

## Symptom

`spl_thread_start` (`runtime_thread.c:1060-1078`) created the pthread/Win32 thread
first and only then called `alloc_handle(HANDLE_THREAD, td)`. `alloc_handle`
returned 0 when the 4096-slot handle table was full. The caller then saw
handle 0 ("spawn rejected") although the worker was live and owned `td`. A caller
that fell back to inline handling (see
`http_server_spawn_reject_handle_zero_drops_connections_2026-12-16`) would handle
the same work twice, and the thread data was never joined or freed through a handle.

## Fix

- Added `HANDLE_RESERVED` to `HandleType` so reserved slots are neither `HANDLE_FREE` nor `HANDLE_THREAD` (ensuring `get_handle(h, HANDLE_THREAD)` returns `NULL` until thread creation succeeds and publishes).
- Added `reserve_handle()`, `publish_handle()`, and `cancel_reserved_handle()`.
- Hardened `free_handle()` under `HANDLE_WRLOCK()` so double-free (`g_handles[handle].type == HANDLE_FREE`) is a no-op and never pushes a duplicate slot onto `g_freelist`.
- Updated `spl_thread_start(RtThreadData* td)` to call `reserve_handle()` before `SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1` / `CreateThread`. When `handle <= 0`, it frees `td` and returns `0` without starting an OS thread; when OS thread creation fails, it calls `cancel_reserved_handle(handle)` and `spl_thread_data_free(td)` and returns `0`; on success, it initializes `td` before thread launch and calls `publish_handle(handle, HANDLE_THREAD, td)` after launch.

## Verification

- C reproducer (`test/01_unit/runtime/thread_start_table_full_test.c` compiled with `clang -O2 -std=gnu11 -Wall -Wextra -Werror` against `src/runtime/runtime_thread.c` and `src/runtime/runtime_memtrack.c`): fills all 4095 handle slots via `spl_mutex_create()`, verifies both `rt_thread_spawn_isolated` and `rt_thread_spawn_isolated_with_args` return `0` with 0 worker invocations after 50 ms, frees one slot and verifies both spawn/join/free succeed, and verifies full 4095-slot capacity restoration (`PASS: thread_start_table_full capacity=4095`).
- `test/01_unit/runtime/thread_start_table_full_spec.spl`: 1 passed, 0 failed on Stage-4 `simple.exe` (`rc.71`).
- `test/01_unit/runtime/thread_handle_reservation_contract_spec.spl`: 2 passed, 0 failed on Stage-4 `simple.exe` (`rc.71`).
- `close_evidence reproducer=test/01_unit/runtime/thread_start_table_full_spec.spl prevention=test/01_unit/runtime/thread_handle_reservation_contract_spec.spl`

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `closed` on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `clang -O2 -std=gnu11 -Wall -Wextra -Werror` on `test/01_unit/runtime/thread_start_table_full_test.c` + `src/runtime/runtime_thread.c` + `src/runtime/runtime_memtrack.c`: `PASS: thread_start_table_full capacity=4095` (`rc=0`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/runtime/thread_start_table_full_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `1/1 ok` (`rc=0`, `139.70s`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/runtime/thread_handle_reservation_contract_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `2/2 ok` (`rc=0`, `135.01s`).
