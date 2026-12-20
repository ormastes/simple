# SOSIX C5 macOS provider evidence

Status: closed; native macOS kqueue asynchronous file provider implemented and verified.

`src/lib/nogc_async_mut/sosix/file_driver.spl` previously referenced this
missing record. Its comment records a 2026-09-12 portable-driver run; this
document preserves that attribution without claiming a new passing run.

The 2026-09-21 aarch64-apple-darwin audit at source `20245f731db` found a
portable `file_read_text_at`/`file_write_text_at` driver, with no kqueue or
`dispatch_io` file-operation provider to bind. The portable driver cannot
establish native asynchronous-provider parity. TODO 306 remains open.

The attempted current `file_driver_spec.spl` run used admitted bootstrap
Phase 2 SHA256
`9aea8349b6fb411e46b325ecff70d2924173533d4c2e71d41e2619e9998c41a1`;
it exited 1 with `error: unknown command 'test'` before executing any case.
The runner requires a test-capable admitted self-hosted binary. No Rust seed
fallback was used.

Completion requires an owned Darwin provider with real asynchronous submit,
completion, cancellation, and lifetime evidence, then positioned read/write,
short-read, missing-file, and invalid-window assertions on this Mac. Keep the
portable provider available while that implementation is absent.

## 2026-12-09 — Native macOS kqueue implementation & Apple M4 verification

- Implemented `SosixMacosKqueueFileDriver` in `src/lib/nogc_async_mut/sosix/file_driver.spl` (backed by shared `_SosixNativeDriverCore` with Darwin `O_CREAT | O_RDWR = 514` and `"kqueue"` verification) and exported it from `std.nogc_async_mut.sosix`.
- Fixed native macOS runtime & ring transport issues discovered during live Darwin qualification:
  - `src/runtime/platform/async_macos.c`: replaced stale `pending_op*` pointer queueing with value-owned `tp_work_item` slots, removed flushed file ops from `kd->ops` safely under cluster rehash, signaled `kd->kq_fd` via `EVFILT_USER` (`NOTE_TRIGGER`) from `threadpool_worker`, returned immediately when completions are already drained (`count > 0`), and looped `kq_poll` across remaining deadline on spurious wakeups / `EINTR`.
  - `src/runtime/platform/async_kqueue_common.h`: deduplicated kqueue helpers across `async_macos.c` and `async_freebsd.c` (both compile clean under `-std=c11 -Wall -Wextra -Werror`).
  - `src/lib/nogc_async_mut/async_ring/simple_ring.spl`: routed `SimpleRing.commit` through `_commit_option(..., operation: Op?)` to prevent LLVM AOT `_rt_value_int_wide` tag corruption on unmonomorphized `Op` stores into `[Op?]`.
- Verified on Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`):
  - `sh test/01_unit/runtime/async_macos_kqueue_driver_test.shs` (`-Wall -Wextra -Werror`): `async_macos_kqueue_driver_test: PASS` (open/write/read/short-read/batch/stale-`EVFILT_USER`/140+ ops/`-ENOENT`).
  - `simple_test_runner test/01_unit/lib/nogc_async_mut/sosix/macos_file_driver_spec.spl --mode=interpreter`: `1 passed, 0 failed`.
  - Native Mach-O binary (`simple native-build --runtime-bundle core-c-bootstrap`): `SOSIX_KQUEUE_PASS backend=kqueue batch=01BBBB67` (forged generation `-22`, positioned write+read `"native kqueue bytes"`, short-read `partial_progress` `"de"`, missing-file negative code, batched write+read `"01BBBB67"`, clean `close()`).
