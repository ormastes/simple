# macOS test runner monitor spawn crash

Status: fixed. Severity: P1. Verified on Apple M4 macOS 26.5 on 2026-12-09.

The `simple` crash reports at 13:24:44, 13:43:16, and 14:46:14 local time
show `SIGSEGV` / `KERN_INVALID_ADDRESS`. The faulting stack includes
`_platform_memmove` → `rt_process_spawn_async` →
`ensure_kill_monitor_running` in
`src/lib/nogc_sync_mut/test_runner/system_monitor.spl` (around line 664).
The last function launches `sh scripts/resource/kill_simple_monitor.shs`.

The reports list 271–349 GB of **virtual** writable regions, but only 192 KB
resident in those regions at the crash snapshot. This is not evidence of
271–349 GB physical memory consumption. Current `memory_pressure` reported
88% system-wide memory free; a one-second `vm_stat` sample had zero pageouts
and zero swapouts. These observations support an invalid-access diagnosis,
not a confirmed out-of-memory kill.

The newer 15:54:34 `simple` crashes are separate `SIGBUS`/`SIGSEGV` faults in
the lint path with approximately 93 MB writable virtual regions. The earlier
focused spec's child exit remains inconclusive; its exact crash identity was
not established from these reports.

Next: reproduce with a bounded single monitor launch on an admitted
self-hosted binary, inspect the native `rt_process_spawn_async` argument ABI
and buffer lifetime, and add a regression test. Do not repeat the full suite
until this path is fixed. macOS process listing and unified logging are
unavailable inside the current sandbox.

Source mitigation added on 2026-09-26: both test-runner monitor modules now
launch this one macOS safeguard through the existing synchronous shell facade
with a detached `nohup sh` command and check that a positive PID was returned.
The shell form returned a PID in a local command probe. The Simple source path
has not run on a source-matched pure-Simple binary, so the crash is still open.
The underlying `rt_process_spawn_async` bug also remains open for other users.

The two owned C runtime variants now prepare argv in the parent and use
`posix_spawnp` on macOS; invalid argument counts and a missing argument array
are rejected before dereference. A focused self-check linked separately
against `runtime.c` and `runtime_legacy_core.c` passed on this macOS host:
real `/bin/sh` exit 7 while a second thread was live, null/negative/oversized
argument cases, and missing-executable rejection. The count cap is Apple-only;
null argument elements are rejected there too. Both translation units passed
Clang syntax checks. This is native boundary evidence only;
Simple codegen/FFI, the test runner, and the full distributed build still need
a fresh source-matched pure-Simple qualification pass. The bug remains open.

## Release-source test-runner mitigation (2026-10-28)

The current release source still called `rt_process_spawn_async` from both
Unix monitor owners. Those branches now use the synchronous shell facade to
run `nohup sh <quoted-script>`, detach all standard streams, and require a
positive PID before reporting startup. Native Windows retains its async
`cmd /c` branch and now checks the returned PID. This removes the test-runner
monitor from the known Darwin async-spawn path; the underlying runtime defect
remains open for other callers.

`test/01_unit/lib/test_runner/monitor_process_launch_spec.spl` exercises a real
detached harmless child, checks its PID is live, terminates it, and covers
script paths containing spaces and apostrophes. Both this spec and the existing
app system-monitor spec pass on the Phase 1 interpreter. No Phase 2 rebuild or
qualification is claimed.

Failure calibration on the same Phase 1 binary: temporarily removed the
helper's missing-file guard, then ran the focused spec. The negative case went
red (`expected 50410 to equal ""`, 1 of 2 examples failed) because the shell
returned a positive PID for the absent script. Restoring the guard returned
the spec to 2/2 PASS. The launcher and child are both the same arm64 bootstrap
binary, SHA-256
`59de8c475ac8e364ebbd082d080e435a7aaffb4606d8fbc276a5372dcb3f87e6`; no Phase 2
artifact was used. The duplicate plain-path fixture was removed; the remaining
single fixture path includes both a space and an apostrophe. The POSIX test is
skipped on Windows and verifies the fixture reached `sleep` before testing
termination.

## 2026-11-07 — native spawn probe: no crash reproduced

The self-hosted Stage 2 (`/private/tmp/s3-par/stage2/simple`, sha256 prefix
`d05b5bcf561e6fee`, cranelift, core-c-bootstrap runtime, source `80fbc6a5860`)
native-built a probe that calls `process_spawn_async` 50 times with three argv
elements, then once with `sh scripts/resource/kill_simple_monitor.shs --help`.
All 51 calls returned a positive PID, with no SIGSEGV and exit 0. This covers
the posix_spawnp runtime path. It does not cover the original crash shape:
the full test-runner `ensure_kill_monitor_running` running with live runner
threads, which needs a full-CLI binary. Status stays open, and the original
crash has still not been reproduced.

## 2026-12-09 — Core-C + native Simple qualification & RTLD_DEFAULT fix

- Confirmed `rt_process_spawn_async_value` in `src/runtime/runtime_native.c` builds owned NUL-terminated `RtProcessValueArgv` buffers and frees them cleanly after `rt_process_spawn_async` (`posix_spawnp`), and both test-runner monitor launchers route through `sosix_launch_background_script`.
- Fixed `spl_dlsym_process_checked` in `src/runtime/runtime_dynload.c`, `src/runtime/runtime_native.c`, and `src/compiler_rust/runtime/src/value/wsffi_native.rs` to use `RTLD_DEFAULT` instead of `NULL` on Darwin/BSD so process-global symbol lookup succeeds in Core-C binaries without falling over on Mach-O two-level namespaces.
- Added `test/01_unit/runtime/rt_process_spawn_async_macos_test.shs` and `test/01_unit/lib/test_runner/macos_monitor_spawn_safety_spec.spl`.
- Verified on Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`):
  - `sh test/01_unit/runtime/rt_process_spawn_async_macos_test.shs`: `process_spawn_value_counted_text_selfcheck: PASS` (`ok dlsym name is read by length (rc=0)`) and `PASS: rt_process_spawn_async_macos_test passed on both Core-C and legacy runtimes`.
  - `simple_test_runner test/01_unit/lib/test_runner/macos_monitor_spawn_safety_spec.spl --mode=interpreter`: `1 passed, 0 failed`.
  - Native Mach-O binary (`simple native-build --runtime-bundle core-c-bootstrap`): `MACOS_SPAWN_SAFETY_PASS os=macos monitor_pid=21234 spawns=25` (25× `process_spawn_async` + `process_wait == 7`, missing-binary rejection without fault, and detached monitor script launch + cleanup).
