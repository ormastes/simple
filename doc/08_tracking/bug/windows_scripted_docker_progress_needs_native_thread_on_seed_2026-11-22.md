# Scripted Windows Docker cooperative progress refuses under the seed on a Windows host

- **Status:** RESOLVED (2026-11-22) by owner decision (b): native lane only, the guard stays strict; follow-up OPEN (2026-12-14): two orchestrator system specs, see last section
- **Component:** `src/lib/nogc_sync_mut/io/windows_command_domain_v4.spl:10-16`
  (`windows_command_registry_thread_v4`), used by
  `src/lib/nogc_async_mut/container/providers/windows/docker_runtime_v1.spl:525-575`
  (`progress_begin_v2`, `progress_poll_v2`)
- **Found:** 2026-11-22, Phase 1 (seed `ac2e90625c2a`) run on Windows 11 (build 26300).

## Symptom

`test/01_unit/lib/nogc_async_mut/container/providers/windows/docker_server_network_v6_spec.spl:288`
"uses the same network stages in bounded cooperative progress" fails with
`expected blocked to equal ok`; the operation reason is
`windows-command-canonical-thread-required` at stage `engine` after 3 scripted replies.
22 of 23 examples pass. The non-Windows branch of `windows_command_registry_thread_v4`
admits scripted turns (code path; not executed here).

## Cause

On Windows, `windows_command_registry_thread_v4(scripted)` ignores `scripted` and always
calls `windows_command_thread_check_v2()`, which needs
`rt_windows_pty_owner_thread_guard_v1() == 1`. The Rust seed's runtime returns `0` by
design (`src/compiler_rust/runtime/src/value/sffi/process_environment_v1.rs:221`, "The
Rust lane has no shared native PTY owner-thread binding"). So a scripted provider, which
never touches a native command owner, still cannot poll progress under the seed on a
Windows host. The non-Windows branch admits `scripted`.

## Unblock condition

Owner decision: either (a) scripted progress on Windows skips the native thread guard as
on other hosts (scripted turns never enter the native registry), or (b) the requirement
is deliberate and this example must run only on a native core-C lane, in which case the
spec needs that host/runtime precondition stated. Until then the example stays RED on the
Windows seed lane.

## Decision and change (2026-11-22)

Owner decision: (b), native lane only. `windows_command_registry_thread_v4` is not
relaxed. The example in `docker_server_network_v6_spec.spl` is now gated by that same
predicate: when `windows_command_registry_thread_v4(true)` returns an error, the spec calls
the existing describe-level `skip(name, reason)` with reason
`NOT_RUN: native Phase 2+ lane only; registry thread unavailable here: <error>`. Otherwise
the example runs unchanged. The skip sits at describe level and not inside the `it`. An
`it` whose body skips is still tallied as passed, which would turn a skip into a pass.

Phase 1 on this Windows host: `Results: 22 total, 22 passed, 0 failed, 1 skipped`, verdict
`skipped=1`. The skip line carries the NOT_RUN reason
`windows-command-canonical-thread-required`. The native-lane run of this example has not
been done yet. It needs a native test runner (Phase 4 full CLI); the Phase 2 bootstrap CLI
has no `test`.

## Same refusal in two orchestrator system specs (2026-12-14, OPEN: needs owner decision)

Re-run singly on Windows 11 (build 26300), base `25ba811a151`, seed
`simple-local-20261205-lazyjit-beta.exe`:

- `test/03_system/app/orchestrator/feature/host_execution_windows_progress_v4_spec.spl`:
  6 total, 1 passed, 5 failed. The passing example uses the finite
  `host_authorized_execute_v2` path. The 5 failing ones use the cooperative v4 path.
- `test/03_system/app/orchestrator/feature/host_agent_terminal_context_v2_spec.spl`: the
  first example fails with `expected windows-command-canonical-thread-required to equal`.
  Two later examples fail on `terminal_retained_cleanup_v2.is_none()` because the first left
  the carrier set.

A probe on the same fixture (`host_windows_progress_fixture_v4`) printed
`windows-command-canonical-thread-required` for all of
`windows_command_registry_thread_v4(true)`, `simple_container_execution_begin_v4` and
`host_authorized_execution_begin_v4`. The cause is the one above: the guard stays strict,
and the seed returns `0`.

Under decision (b) these examples are native-lane only. They are NOT gated yet. A
describe-level `skip` gate like the one in `docker_server_network_v6_spec.spl` needs the
owner to approve extending (b) to these two specs. Until then they stay RED on the Windows
seed lane. No product code was changed.
