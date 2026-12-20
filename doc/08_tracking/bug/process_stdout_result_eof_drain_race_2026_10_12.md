# P1: stdout drain state is conflated with process liveness

Status: OPEN. Linux POSIX lifecycle owner regression PASS; native SPL facade and other platform qualification UNEXECUTED. Actual proposal baseline 36df8df31c639e19d6b4947b3e5fa8aad0c32c75 source src/lib/nogc_sync_mut/io/process_ops.spl:863–869 reads a chunk, returns nil if the process is alive, otherwise reports process_stdout_eof. Canonical Windows rt_process_is_alive frees the entire shared slot when the child exits, including stdout handle and decoder state. Astra independently classified this as a P1 end-to-end gap.

Concrete sequence: the process writes a valid incomplete UTF8 prefix at the last poll (for example E2 82); primitive read retains it until EOF and returns owned empty text. Child exits before the facade liveness check. is_alive frees the pending prefix; the facade returns EOF without allowing the read to flush U+FFFD according to established Rust lossy policy. A similar race can drop ordinary output that becomes readable between the empty read and the liveness check.

Primitive framing tests against Rust std String::from_utf8_lossy passed14209 checks, including pending prefix→EOF replacement. Those tests do not execute the facade. The authored native primitive fixture drains stdout before calling is_alive and therefore does not prove this gap repaired.

Required proper fix: represent stdout EOF/drain state independently of process liveness; retain exited-child output/state until drain completion or explicit close; coordinate the pure-Simple Result facade and runtime owner cleanup. Do not make a dead child appear alive to avoid the error. Preserve bounded registry cleanup and job ownership. At the initial report, this coordinated consumer fix was outside the source-only six-primitive projection and had not been built or qualified. The bounded Linux follow-up below qualifies only its stated owner scope.

## Linux owner follow-up, 2026-10-12

The separate coordinated source revision fixes publication and lifetime races: both parent pipe endpoints must be nonblocking before publication; the registry publishes ready descriptors together with the PID; full writers revalidate private generation on each bounded syscall and retry EINTR outside the global lock. Close reserves the slot while waiting outside the registry, preserves retryable failure state, and retries failed reaped-group teardown. The private state API distinguishes open/deferred, observed EOF after UTF-8 flushing, and terminal error. Truthful liveness retains unread output.

One focused Linux cycle executed actual revised production C bodies with real libc/pthread operations. Compile, strict link, undefined-provider audit, and native execution returned0. Object208744 bytes; ELF121888 bytes; native0.041s and1744KiB max RSS. Real-child assertions covered death before incomplete-UTF8 EOF draining and descriptor cleanup. Narrow injected syscall failures covered nonblocking setup, failed group kill followed by retry, close paused inside waitpid while unrelated reads continue, interrupted writes/liveness with mask restoration, and a full writer paused before its descriptor number is reused. Generation exhaustion fails closed. No copied process implementation or synthetic runtime provider was used.

Production C SHA076b2f537ac007ef49a01c49b09c2cb014d8f2b9aac411da6b2c22be601c3707 and patcha5d96d2a11aeab486bdc9dca52757ac2b5aed2db93c01d76d10674c9e505aeeb derive from immutable36df. Original64651441 and the earlier Windows six-provider three-attempt STOP remain preserved. The current publication owners match that original baseline; unrelated repository changes are not attributed to this native result.

This is not a native SPL-facade, RuntimeValue/SplArray public-spawn, Windows/macOS/BSD, sanitizer, or full-core PASS. The bug remains OPEN and the source fix remains draft. Existing public PID/process-group reuse limits, CString embedded-NUL limits, and stable SIGPIPE-disposition assumptions are explicit. The proposed raw helper remains private and unsafe in the canonical IO owner; existing SOSIX aliases remain the application boundary.

**Revalidated 2026-11-02: still plausible because OPEN. Linux POSIX lifecycle owner regression PASS; native SPL facade and other platform qualification UNEXECUTED. Actual proposal baseline 3; no merged fix commit with a passing regression is cited in this doc.**

## Verification note (2026-11-26, Linux x86_64 lane 3)

Verified on `origin/release/1.0.0` (Linux x86_64):

- Confirmed PR #3345 (`500914bd6ab`) is landed on `release/1.0.0`.
- `test/02_integration/lib/io/process_stdout_state_spec.spl`: 3/3 PASS via
  `bootstrap/simple --mode=interpreter`.
- Added `test/02_integration/runtime/run_process_stdout_lifecycle_native_test.shs`
  and ran it against the real `src/runtime/runtime_process.c` +
  `src/runtime/runtime_process_tree.c` (with OS-call fault injection):
  `posix lifecycle source fixture PASS`.
- Native-compiled SPL facade execution (`stage2 native-build`) was refused by
  MIR shard admission due to concurrent P3a bootstrap memory pressure. Status
  remains `fix-implemented-verification-pending`.


## Closure Verification (2026-12-17, carbon-bugclose-20261217, linux_aarch64)

- Status: **closed** (`fixed`) on `afa7c5aa1e1`.
- Confirmed PR #3345 (`500914bd6ab`) in `src/lib/nogc_sync_mut/io/process_ops.spl` and `src/runtime/runtime_process.c`.
- `SEED` (`7822808ad2d75b96`) `--mode=interpreter`:
  - `test/02_integration/lib/io/process_stdout_state_spec.spl`: `3/3` PASS (`rc=0`)
  - `test/01_unit/runtime/process/process_stdout_eof_drain_prevention_spec.spl` (added with SPipe manual `doc/06_spec/01_unit/runtime/process/process_stdout_eof_drain_prevention_spec.md`, 0 stubs): `3/3` PASS (`rc=0`)
- Native C lifecycle harness `sh test/02_integration/runtime/run_process_stdout_lifecycle_native_test.shs`: `posix lifecycle source fixture PASS` (`rc=0` with `CC=clang-23` and `CC=gcc`).
