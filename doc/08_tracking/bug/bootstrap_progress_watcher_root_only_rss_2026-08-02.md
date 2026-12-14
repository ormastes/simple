# Bootstrap progress watcher reports only wrapper RSS

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — Status Fixed for future canonical runs; tree_* fields added, tests cover
## Verified 2026-11-25 — closure confirmed on release/1.0.0

2026-11-25 re-verification (work/p3-baq-20261125): the fix is real in the
current tree. `scripts/bootstrap/bootstrap-progress-watch.shs` emits
`tree_cpu_pct`/`tree_rss_kb`/`tree_processes` (plus pgroup and root_rss_kb
fields) from a single process-table snapshot, and the tests named by the fix
exist: `test/01_unit/scripts/bootstrap_progress_watch_tree_test.shs` and
`test/01_unit/scripts/bootstrap_progress_watch_macos_test.shs`, plus the wired
guards `scripts/check/check-bootstrap-progress-watch.shs` and
`check-bootstrap-progress-watch-windows.shs`. Verified by code inspection on a
Windows host (the shell watcher tests are POSIX-side); no re-run of the live
canonical-run repro. Remains resolved.

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Status

Fixed for future canonical runs. The active canonical run was not restarted or
modified.

## Measured defect

Canonical source `71ebd8dae6c0` launched
`scripts/bootstrap/bootstrap-from-scratch.sh` as PID 3554675. At 121 seconds,
`bootstrap-progress.log` reported `rss_kb=2600`, the shell wrapper alone. At the
same instant, the wrapper plus its build descendants consumed approximately
7,708 KiB after excluding the watcher subtree: 2.96 times the recorded value.
The process had not yet launched a compiler, so the same root-only sample would
hide nearly all RSS once Stage 2, Stage 3, or Stage 4 consumed GiB.

Cycle 2 reproduced the gap: at process elapsed 2:17, root PID 3879774 used
2,596 KiB while the root and build-side descendants used 7,692 KiB after the
existing watcher was excluded, again 2.96 times the recorded value.

The cause was a single `ps -p "$watch_pid"` query. Child compilers are launched
beneath that PID but were never included.

## Fix

Keep the existing `pid`, `cpu_pct`, and `rss_kb` root-process fields unchanged.
Add transitive `tree_cpu_pct`, `tree_rss_kb`, and `tree_processes` fields from
one process-table snapshot per interval. Exclude the watcher and all of its own
descendants so monitoring overhead is not charged to the compiler tree.

Tests cover an exact two-process nested tree, an adjacent leaf with identical
root/tree RSS, and an already-exited PID retaining the prior terminal format.

## Next measured bottleneck, not changed here

Cycle 1 remained at the `starting` milestone for 197 seconds and then failed
admission because the clean worktree lacked the ignored Rust seed/runtime
authority; no compiler stage launched. At 155 seconds, its active build-side
descendant was still the per-file fingerprint/source-authority shell chain.
That prebuild latency is separately measurable, but source and tool authority
are admission inputs. It must not be shortened by dropping hashes or snapshots;
this fix deliberately does not change it.

