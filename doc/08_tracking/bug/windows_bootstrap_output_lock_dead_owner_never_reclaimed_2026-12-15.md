# Windows bootstrap output lock left by a killed owner is never reclaimed (2026-12-15)

- Status: fix-implemented-verification-pending. Priority: P1.
- Symptom: after a bootstrap process was killed for memory (MEM_COMMIT 1455), its
  `portable-hardlink-lock-v2` lock (`<storage>/build/.simple-bootstrap-locks/.output-*.lock`
  plus `.claim.*`, fields owner_pid/owner_start_hex/owner_pgid) stayed held. The next
  `phase2.shs` looped `windows-process-observer: Exception calling "GetProcessById" with
  "1" argument(s): "Process with an Id of 26392 is not running."` and ended with
  `error: timed out waiting for bootstrap output ownership`
  (`scripts/bootstrap/bootstrap-from-scratch.sh`).
- Root cause: `claim-state` in `scripts/check/lib/portable-hardlink-lock.pl` only answered
  `live` or `unknown` for native Windows claims; a dead native owner (observer exception)
  was indistinguishable from an unreadable one, so the lock stayed held forever.
- Fix: `scripts/resource/windows-process-observer.ps1` identity mode now maps only the
  `GetProcessById` "not running" ArgumentException to exit status 3 (owner absent);
  every other failure keeps exit 1. `windows_native_identity` records exit 3 and
  `claim-state` reports `dead` only in that case; timeouts, crashes and reused PIDs
  stay `unknown` (fail closed).
- Tests: `scripts/check/check-windows-process-observer.ps1` (dead PID marked absent,
  invalid PID not, exit codes 3/0) and `scripts/bootstrap/tests/portable-lock-stale-owner-test.shs`
  (exited native owner now `dead` and reclaimed; previously asserted `unknown`/held,
  which encoded this bug). Both fail without the fix.
- Orphan guard (Fable review): owner-absent is refused (exit 1, lock stays unknown) while any
  process still has ParentProcessId == owner PID. A handle-held exited owner stays unknown.
- Verification pending: a real phase2 run over a stale lock.
