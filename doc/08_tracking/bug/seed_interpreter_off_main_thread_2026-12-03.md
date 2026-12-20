# Bug: the Rust seed interprets every program off the process main thread (2026-12-03)

Status: FIXED on the seed (`src/compiler_rust/driver/src/main.rs`). Library check unchanged.

## Symptom

In the Linux QEMU guest run (`check-linux-orchestrator-host-qemu.shs --run-specs`, seed
`a02ac5abb6f2…`), `test/03_system/tools/linux_service_native_identity_v3_spec.spl` failed 3 cases:
`real installed epoch unavailable:linux-machine-policy-main-thread-required`.

## Cause

`linux_machine_process_origin_check_v1` (`src/lib/nogc_sync_mut/io/linux_machine_process_origin_v1.spl`)
refuses unless `gettid() == getpid()`. That check is correct: the policy owner pins its procfs origin
on the thread-group leader.

The seed's `main()` never ran the program on that thread. To get a 64 MB stack it spawned `real_main`
on a helper thread named `simple-main`. So `gettid() != getpid()` in every seed process. The
`_SIMPLE_STACK_SET` marker skips the hop, but the test runner (`execution.rs`) and the process
spawners strip it, so every spec child hopped again.

This is not about the runner's child process. A child is its own thread-group leader. The
self-hosted binary has no such trampoline (no `setstacksize`/`RLIMIT_STACK` in `src/runtime`), so
the defect is seed-only.

Host repro on the same seed binary (aarch64 host, probe calls `getpid`, `gettid` and the origin check):

| invocation | pid / tid | origin check |
|---|---|---|
| `simple run probe.spl` | 1978167 / 1978168 | `linux-machine-policy-main-thread-required` |
| `_SIMPLE_STACK_SET=1 simple run probe.spl` | 1978611 / 1978611 | `ok` |
| `simple test probe_spec.spl` | 1979937 / 1979944 | `linux-machine-policy-main-thread-required` |

## Fix

On Linux, `main()` now gives the main thread the large stack.

- If the soft `RLIMIT_STACK` is already at least 64 MB (or unlimited), `real_main` runs on the main
  thread.
- Otherwise the seed raises the soft limit and re-execs once through `/proc/self/exe`. `execve`
  keeps the pid, argv, env and fds, so a unit's `MainPID` is still this process. The
  `_SIMPLE_STACK_REEXEC` marker prevents a loop and is never passed to children.
- If the hard limit forbids raising, or setrlimit or exec fails, the seed falls back to the old
  helper thread.

Side effect: child processes inherit the 64 MB soft stack limit. This is the same as running under
`ulimit -s 65536`.

Verification is recorded in `doc/03_plan/agent_tasks/simple_orchestrator_status_20261126.md`
(seed diagnostic section).
