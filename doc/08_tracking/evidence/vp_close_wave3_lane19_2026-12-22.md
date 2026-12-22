# Wave 3 Lane 19 — `rss_guard_misses_process_with_exited_first_thread_2026-12-22`

- **Date:** 2026-12-22
- **Environment:** `linux_aarch64`
- **Fix commit:** `567a7b91d60a8153a1aca90c8aba288013c9b308`
- **Scope:** `platform_specific` (`target_os=linux`), `infrastructure.ci`, `implementation`, `reviewed`

## Root Cause
When a Linux thread-group leader exits via `SYS_exit` while sibling threads keep running, `/proc/<pid>/stat` reports `state=Z`, `vsize=0`, `rss=0` alongside `num_threads > 1`, `/proc/<pid>/status` omits `VmRSS`, and `/proc/<pid>/smaps_rollup` fails with `ESRCH`, while `/proc/<pid>/task/<tid>/stat` and `/proc/<pid>/task/<tid>/smaps_rollup` on any live sibling report the process's real shared `mm` RSS/PSS.

## Fix Summary
- `scripts/resource/process-tree-rss-watchdog.pl`:
  - `parse_proc_stat_record`: parse field 20 (`num_threads`) into `threads`.
  - `observe_proc_task`: when a zombie leader has `num_threads > 1`, scan `task/<tid>/stat` for a live sibling thread and return its shared `mm` RSS with `zombie => 0`; return `undef` only when `opendir` fails with `ENOENT`/`ESRCH` (preserving `$record` on permission errors).
  - `proc_task_exited`: treat `state=Z` with `num_threads > 1` as still alive.
  - `pss_charge_kib`: fall back to a live sibling's `/proc/<pid>/task/<tid>/smaps_rollup` when the exited leader's `smaps_rollup` is unreadable.
- `scripts/check/check-watchdog-proc-stat-detached-zombie.shs`: added multi-threaded `Z` leader cases for `proc_task_exited` and fake-`/proc` `observe_proc_task` (live sibling shared RSS not doubled, missing `task/` dir returns `undef`, single-threaded `Z` stays zombie).
- `test/01_unit/scripts/rss_watchdog_exited_leader_repro_spec.spl`: executes `check-watchdog-proc-stat-detached-zombie.shs` and verifies exit 0 and `PASS` output.
- `test/01_unit/scripts/rss_watchdog_exited_leader_prevention_spec.spl`: guards the multi-threaded exited-leader handling across `parse_proc_stat_record`, `observe_proc_task`, `proc_task_exited`, and `pss_charge_kib`.

## Verification
- `perl -c scripts/resource/process-tree-rss-watchdog.pl`: syntax OK
- `sh scripts/check/check-watchdog-proc-stat-detached-zombie.shs`: `PASS — 21 detached-task and exited-leader cases verified`
- Negative check against `origin/release/1.0.0:scripts/resource/process-tree-rss-watchdog.pl`: failed as expected (`FAIL — zombie leader with num_threads=2 must not count as exited`)
- `sh test/01_unit/scripts/process_tree_rss_watchdog_test.shs`: all 8 suites PASS (`shared-pss`, `unique-pss`, `shared-unreadable`, `clean-file-pss`, `shared-cgroup`, `unique-cgroup`, plus core watchdog contract)
- Live `linux-aarch64` exited-leader 96 MiB worker probe (leader exited at t=0.05s, worker allocated 96 MiB at t=0.35s):
  - `--max-rss-kib=65536 --rss-cap-mode=enforce`: exit `88` (`status=rss-cap-exceeded`, `peak_rss_kib=108040`, `peak_charge_kib=110444`, `charge_source=cgroup`, `samples=9`, `quiescent=1`)
  - `--max-rss-kib=524288 --rss-cap-mode=enforce`: exit `0` (`status=complete`, `peak_rss_kib=108040`, `samples=22`, `quiescent=1`)
- `test/01_unit/scripts/rss_watchdog_exited_leader_repro_spec.spl`: `1/1 PASS`
- `test/01_unit/scripts/rss_watchdog_exited_leader_prevention_spec.spl`: `2/2 PASS`
