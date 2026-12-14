# macOS Process-Group Resource Receipt

Status: closed; Darwin V2 owned process-group resource receipt implemented and verified on Apple M4 macOS 26.5.

Owner: runtime/process provider maintainer.

Current source boundary: macOS has process-group/RLIMIT enforcement and legacy bounded execution, but the owned observed provider currently requires Linux pidfds and degrades to `ResourceEvidenceQuality.Unavailable`. Direct-child `ru_maxrss` byte semantics are already handled in the Unix receipt code.

Unblock work:

1. Permit the owned slot lifecycle to use start-identity plus `wait4`/`killpg` when pidfds are unavailable.
2. Retain direct-child CPU/max-RSS and sample descendant processes with documented process-only/sampled-tree quality.
3. Run direct-child, descendant, timeout, signal, and external-cancel fixtures on macOS.
4. Confirm every kill/wait path rejects `pid <= 0` and that unsupported counters remain unavailable.

Resume command on the macOS host: build the source-matched runtime and run `bin/simple test test/03_system/app/perf/feature/simple_build_test_abnormality_detection_spec.spl` with the macOS platform rows enabled.

## 2026-09-21 macOS audit

An aarch64-apple-darwin host is available. Source revision `20245f731db` still
returns `ENOTSUP` from both `owned_process_start` and
`rt_process_owned_poll_v2` under `#ifndef __linux__` in
`src/runtime/runtime_process_owned.c`. `owned_start_identity` returns zero
outside Linux and the start path requires a live pidfd. Merely rerunning the
system spec cannot implement these capabilities.

Keep this item open until a Darwin owner provides a stable start identity,
pins its unreaped child through group signaling and exact wait, and records
truthful direct-child or sampled-tree usage. The existing `ru_maxrss` byte
conversion alone does not admit the provider. The available bootstrap Phase 2
binary has no `test` command; full SSpec execution needs a test-capable admitted
self-hosted binary. Do not record unsupported receipts as platform parity.

## 2026-12-09 — Darwin V2 owned process-group implementation & Apple M4 verification

- Implemented Darwin `RT_OWNED_DARWIN_V4` owned process-group resource sampling and lifecycle in `src/runtime/runtime_process_owned.c`:
  - `owned_sample_process_group(pid_t pgid)` via `sysctl(KERN_PROC_PGRP)` + `proc_pidinfo(PROC_PIDTASKINFO)` + `proc_pid_rusage(RUSAGE_INFO_V2)` accumulating RSS, footprint, and I/O counters across group members (`SampledTree` evidence flag).
  - Hardened `owned_signal_group` / `owned_signal_group_pinned` on Darwin (`pid <= 0` guard, handling XNU `EPERM` on `SIGKILL` of zombie-only process groups).
  - Enabled Darwin sync bounded/observed-bounded and V2 async lifecycle (`start_v2`, `poll_v2`, `cancel_v2`, `result_v2`, `collect_v2`, `observation_v1`) while keeping V3 explicitly returning `ENOTSUP`.
- Updated `src/runtime/test/runtime_process_observation_v4_darwin_selfcheck.c` and added `test/01_unit/runtime/runtime_process_owned_darwin_v2_test.{c,shs}` + `test/01_unit/lib/nogc_sync_mut/io/macos_resource_scope_receipt_spec.spl`.
- Verified on Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`):
  - `sh scripts/check/check-sosix-v4-darwin-foundation.shs`: all 4 Darwin V4 C selfchecks PASS (`-Wall -Wextra -Werror`).
  - `sh test/01_unit/runtime/runtime_process_owned_darwin_v2_test.shs`: PASS (`direct_and_tree_sampling`, `wall_timeout_and_signal`, `async_v2_and_guards`).
  - `simple_test_runner test/01_unit/lib/nogc_sync_mut/io/macos_resource_scope_receipt_spec.spl --mode=interpreter`: `1 passed, 0 failed`.
  - Native Mach-O binary (`simple native-build --runtime-bundle core-c-bootstrap`) driving `run_in_execution_resource_scope` with Darwin UID process-limit inheritance (`max_pids: 0`): `DARWIN_RESOURCE_SCOPE_PASS direct_rss=2146304 tree_rss=4489216 pids_peak=3`, `TerminationCause.WallTimeout` on `50ms` timeout, and `TerminationCause.Signal` (`sig=11`) on `kill -SEGV $$`.
