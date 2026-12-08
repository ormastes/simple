# Closed, not reproduced: reported parallel-only `value::collections` lib test failures

- **Date:** 2026-12-09
- **Status:** closed, not reproducible locally. Reopen with the exact command,
  commit and host if it is seen again.
- **Crate:** `simple-runtime` (`src/compiler_rust/runtime`), lib tests
- **Source:** Fable post-merge review of PRs #15379 and #15387. The review
  said the failures predate both PRs.

## Reported

`value::collections` lib tests fail in parallel (38 failures) and pass with
`--test-threads=1`. That would point at shared global runtime state, such as
the heap registry shards or a thread-crossing session or scope, that tests
running on other threads can see. The review did not record the exact
command, commit or host.

```bash
cargo test -p simple-runtime --lib value::collections                      # reported: 38 failed
cargo test -p simple-runtime --lib value::collections -- --test-threads=1  # reported: pass
```

## Local attempt (2026-12-09, x86_64 Linux, 20 cores, load ~50)

Each run was capped with `systemd-run --user --scope -p MemoryMax=12G`.

| commit | command | result |
|---|---|---|
| `06387d1a344` (release/1.0.0) + #15558 edits | `--lib value::collections` (parallel), 4 runs | 329 passed, 0 failed, 11 ignored |
| same | `--lib value::collections -- --test-threads=1` | 329 passed, 0 failed |
| `9553b26450e` (#15379 merge) | `--lib value::collections` (parallel) | 328 passed, 0 failed, 11 ignored |
| same | `... -- --test-threads=1` | 328 passed, 0 failed |

The parallel-only class did not reproduce at either commit.

Two deterministic failures were seen during this attempt. They are not
parallel-only and have their own records:
- `runtime_string_invalid_input_ignored_tests_fail_2026-12-09.md`: six
  ignored `test_string_*_invalid` tests, which fail only under
  `--include-ignored`;
- `runtime_io_uring_cancel_test_poll_returns_zero_2026-12-09.md`: the
  io_uring cancel/timeout test.
