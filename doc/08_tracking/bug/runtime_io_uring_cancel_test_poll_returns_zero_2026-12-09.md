# io_uring driver test: poll after a cancelled timeout returns 0, not 1

- **Date:** 2026-12-09
- **Status:** open (P2)
- **Crate:** `simple-runtime`, file `src/compiler_rust/runtime/src/async_driver_sffi.rs`
- **Test:** `async_driver_sffi::tests::io_uring_provider_completes_positioned_io_and_cancellation_once`
- **Found by:** the #15379/#15387 review follow-up. It was split out of
  `runtime_value_collections_lib_tests_fail_in_parallel_2026-12-09.md`.

## Symptom

```
panicked at runtime/src/async_driver_sffi.rs:1030:9:
assertion `left == right` failed
  left: 0
 right: 1
```

Line 1030 is `assert_eq!(rt_driver_poll(handle, 2, 1000), 1);`. It runs after
these calls:
1. `rt_driver_submit_timeout(handle, 10_000)`;
2. `rt_driver_cancel(handle, timeout)`;
3. `rt_driver_flush(handle) == 2`.

The poll returns 0 completions at once: the test reports `finished in 0.00s`,
not after the 1000 ms wait. The earlier steps pass on the same handle:
- the backend name is `io_uring`;
- the positioned write and read both complete.

So the driver is the io_uring provider. Only the cancel/timeout completion
pair is not reaped.

## Reproduction (from `src/compiler_rust`)

```bash
cargo test -p simple-runtime --lib -- --exact \
  async_driver_sffi::tests::io_uring_provider_completes_positioned_io_and_cancellation_once
```

Measured at `e6dad6e0711` (release/1.0.0) on x86_64 Linux, kernel
6.17.0-1032-nvidia, with `kernel.io_uring_disabled = 0`:
- 5 of 5 serial `--exact` runs failed;
- 2 of 2 `--lib async_driver_sffi` runs failed;
- the whole `--lib` parallel run at `06387d1a344` failed it too.

The failure is deterministic on this host, not load-dependent. It has not been
checked on another kernel; the CI lanes run `--workspace --lib` on hosted
Ubuntu, but rust-tests.yml does not run on release lines.

## Not yet established

The cause is not known. Possibilities:
- the provider's handling of an `IORING_OP_ASYNC_CANCEL` / `IORING_OP_TIMEOUT`
  pair;
- a 6.17 kernel behaviour change;
- the poll returning before it waits.
