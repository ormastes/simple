# Wave 3 Lane 20 — `rss_guard_cgroup_check_dies_on_member_exit_2026-12-22`

- **Date:** 2026-12-22
- **Environment:** `linux_aarch64`
- **Fix commit:** `f9a2ac7c77aac49f83225d8f36235416ce000cdf`
- **Scope:** `platform_specific` (`target_os=linux`), `infrastructure.ci`, `implementation`, `reviewed`

## Root Cause
`verify_independent_cgroup` called `bounded_read("/proc/$pid/cgroup", 0)` unconditionally for every member returned by `members($all)` from the last snapshot. When a non-self member exited between the snapshot and the cgroup read, `bounded_read` died on `ENOENT`/`ESRCH`, turning a normal member exit into a fatal measurement failure.

## Fix Summary
- `scripts/resource/process-tree-rss-watchdog.pl`:
  - `bounded_read($path, $protected, $allow_vanished)`: returns `undef` on `ENOENT`/`ESRCH` (from `sysopen` or `sysread`) only when `$allow_vanished` is true; all other errors and existing callers remain fatal.
  - `verify_independent_cgroup($all)`: passes `!$is_self` for `$allow_vanished`, skips non-self members when `bounded_read` returns `undef` or returns `''` with `proc_task_exited($pid)` true, and keeps self (`$$`) and any live member outside the parent cgroup fail-closed.
- `test/01_unit/scripts/process_tree_rss_bounded_diagnostic_test.shs`: adds unmocked `bounded_read` vanished-path checks (allowed only with `$allow_vanished=1`), exited member skip, live out-of-parent member refusal, empty cgroup read refusal when live vs skip when exited, and ensures `$$` never opts into `$allow_vanished`.
- `test/01_unit/scripts/rss_watchdog_cgroup_exit_repro_spec.spl`: executes `process_tree_rss_bounded_diagnostic_test.shs` and verifies exit 0 and `PASS`.
- `test/01_unit/scripts/rss_watchdog_cgroup_exit_prevention_spec.spl`: guards `$allow_vanished` `ENOENT`/`ESRCH` tolerance and `!$is_self` skip/fail-closed behavior.

## Verification
- `perl -c scripts/resource/process-tree-rss-watchdog.pl`: syntax OK
- `sh test/01_unit/scripts/process_tree_rss_bounded_diagnostic_test.shs`: all 14 checks PASS (including `verify_independent_cgroup skips exited members and keeps live escapes and self fatal`)
- `sh scripts/check/check-watchdog-proc-stat-detached-zombie.shs`: `PASS — 21 detached-task and exited-leader cases verified`
- `test/01_unit/scripts/rss_watchdog_cgroup_exit_repro_spec.spl`: `1/1 PASS`
- `test/01_unit/scripts/rss_watchdog_cgroup_exit_prevention_spec.spl`: `2/2 PASS`
