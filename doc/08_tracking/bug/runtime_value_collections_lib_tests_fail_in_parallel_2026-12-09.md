# simple-runtime `value::collections` lib tests reported to fail in parallel

- **Date:** 2026-12-09
- **Status:** open, NOT reproduced locally (see below)
- **Crate:** `simple-runtime` (`src/compiler_rust/runtime`), lib tests
- **Source:** Fable post-merge review of PRs #15379 and #15387. The review
  said the failures predate both PRs.

## Reported

`value::collections` lib tests fail when run in parallel (38 failures) and
pass with `--test-threads=1`. That points at shared global runtime state, such
as the heap registry shards or a thread-crossing session or scope, that tests
running on other threads can see.

Reported reproduction (from `src/compiler_rust`):

```bash
cargo test -p simple-runtime --lib value::collections                      # reported: 38 failed
cargo test -p simple-runtime --lib value::collections -- --test-threads=1  # reported: pass
```

The review did not record the exact command, commit or host.

## Local attempt (2026-12-09, x86_64 Linux, 20 cores, load ~50)

Each run was capped with `systemd-run --user --scope -p MemoryMax=12G`.

| commit | command | result |
|---|---|---|
| `06387d1a344` (release/1.0.0) + PR #15379/#15387 follow-up edits | `--lib value::collections` (parallel), 4 runs | 329 passed, 0 failed, 11 ignored |
| same | `--lib value::collections -- --test-threads=1` | 329 passed, 0 failed |
| `9553b26450e` (#15379 merge) | `--lib value::collections` (parallel) | 328 passed, 0 failed, 11 ignored |
| same | `... -- --test-threads=1` | 328 passed, 0 failed |

So the parallel class did **not** reproduce here at either commit. Next steps:
- get the exact command, commit and host from the reviewer;
- try a host with fewer cores;
- try the `simple-compiler` crate's own `value::collections`.

## Related failures seen on the way (deterministic, not parallel-only)

These are not the reported class. They are recorded here so they are not
lost.

1. `--lib value::collections -- --include-ignored` fails 6 ignored tests, with
   the same result in parallel and with `--test-threads=1`:
   `tests::test_string_{join,replace,split,to_lower,to_upper,trim}_invalid`.
   For example, `runtime/src/value/collection_tests.rs:2051`:
   `assertion failed: rt_string_trim(not_a_string).is_nil()`.
   These tests are `#[ignore]`d. They assert that a non-string argument gives
   nil, and the runtime no longer returns that.
2. The whole `--lib` run (parallel) gave 1681 passed and 1 failed:
   `async_driver_sffi::tests::io_uring_provider_completes_positioned_io_and_cancellation_once`
   at `runtime/src/async_driver_sffi.rs:1030` (`left: 0, right: 1`). It was
   not checked serially, and it may depend on the host's io_uring.

## Two more tests that fail now and then (2026-12-23, aarch64 Linux)

Full `simple-runtime` lib runs of the seed integration branch (5a53be73931) and of release/1.0.0 (c2229183eec). No cause known.

- `cuda_runtime::tests::test_raw_sffi_can_load_and_launch_noop_kernel_when_cuda_is_available`: failed in 1 of 4 runs on the branch, in
  0 of 4 on release ("expected second CUDA context, got -2").
- `value::sffi::env_process::tests::bounded_tuple_facade_frees_owner_tuple_per_spawn`: failed in 1 of 4 runs on the branch, in 0 of 3 on
  release ("owner tuples leaked across 200 spawns: live Tuple delta 187").
