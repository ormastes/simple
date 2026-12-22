# Linux RSS observer dead-task stat race

The canonical repaired-seed build stopped with rss-measurement-failed (exit 89) at peak 2234676 KiB, below its 5859375 KiB cap. The actual stat bytes show a fully dead build_script_bu task in state X, parent 0, group -1, session -1, RSS 0. The observer's unsigned group/session pattern rejected this kernel exit-race record.

Parse the record before inserting it in the live snapshot. Discard X/x tasks only when their recorded RSS is zero. Retain strict malformed-record rejection and reject negative group/session IDs on every live task. Keep the existing complete-record reader, allocation bound, PID binding, reuse-proof starttime, and memory conversion.

The parser regression uses the exact failed-build bytes, a real live /proc record, a multiline command name, a malformed record, negative live group, and a dead-state record with live RSS. All six checks pass. Native linux-proc enforcing watchdog checks report complete/0 below cap, rss-cap-exceeded/88 above cap, and bootstrap-session-escaped/90 for an escaped child. All three report quiescent=1. Evidence is retained under /tmp/simple-rss-dead-task-repair; the original failure remains under /tmp/simple-interpreter-externs-phase1-seed.

No observer backend, resource limit, or observation budget was weakened. The interrupted build still needs a canonical cache-preserving retry; it has no seed handoff or bootstrap admission.

## 2026-12-22: released task that still shows memory

A Stage 2 compiler test on linux-aarch64 stopped after 3 h 10 min (exit 89,
105,691 samples, peak 31,650,208 KiB of 63,500,000) on
`2272885 (clang-23) R 0 -1 -1 ... 287113216 24773`: a clang that was exiting.
The kernel samples a task's memory before its IDs, so a task released in between
reports IDs of a dead task beside its old memory. The earlier fixes accept that
shape only with no memory.

`observe_proc_task` now reads such a record again, at most three times. A released
task has left the PID table, so the second open fails; a new task under the same
PID gives its own record; a shape that stays is still malformed and fatal. The
parser, limits and budgets are unchanged.

Evidence: a stress loop on this host met the race once in 5,253,002 reads, and
the second read found the task gone. The new cases in
`check-watchdog-proc-stat-detached-zombie.shs` fail on the old watchdog. No long
Stage 2 run has passed with the fix yet.

The cap confirmation (`proc_task_exited` and the parent check in
`cgroup_charge_kib`) treated the same record as a live task; both now count it as
exited. That path runs only once summed RSS is at the cap.

Still open, older than this fix and found in its review (bug records
`rss_guard_misses_process_with_exited_first_thread_2026-12-22` and
`rss_guard_cgroup_check_dies_on_member_exit_2026-12-22`):
- A process whose first thread has exited while others run shows as `Z` with RSS 0,
  so the guard misses its memory (reproduced with a 200 MB process).
- `verify_independent_cgroup` dies if a member exits between the snapshot and the
  read of its cgroup. It runs only in diagnostic mode; no script was found that uses it.
