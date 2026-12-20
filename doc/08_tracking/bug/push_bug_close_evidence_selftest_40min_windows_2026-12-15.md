# push-bug-close-evidence selftest takes ~40 min on Windows and blows the push budget

Status: RESOLVED (verified on Windows 11 Git Bash; 19/19 selftest in 11.98 s)
Date: 2026-12-15
Area: pre-push gate `push-bug-close-evidence` (`scripts/check/check-bug-close-evidence.shs`)

## Symptom
On the Windows dev host, three pushes in a row (budgets 900 s, 1800 s, 3000 s) were
killed with "verdict unknown (exit 2)" and no verdict from this gate, blocking every
landing.

## Measured (2026-12-15, Windows 11, Git Bash)
- `sh scripts/check/check-bug-close-evidence.shs --selftest` (19 fixtures): passes,
  real 39m42s (user 17 s, sys 4m05s). Time is process-spawn and git-fixture cost, not CPU.
- Full implicit run `... origin/release/1.0.0..HEAD`: PASS, real 35m50s.
- Input-key computation (27 per-file `sha256sum` spawns, `implicit_selftest_key`):
  roughly 1-4 s per file; not the dominant cost.
- After that one full run, the next push's `push-bug-close-evidence` row took 354 s
  (parallel batch) and the push succeeded.

## Cause
The implicit run executes the whole 19-fixture selftest unless a green marker for the
exact input key exists. The marker is written only after a completed selftest, which
does not fit in the push budget here, so it is never written and every push pays the
full cost again (and is killed).

## Workaround
Run the gate once to completion (`sh scripts/check/check-bug-close-evidence.shs
origin/release/1.0.0..HEAD`, ~40 min) so the marker is recorded. The marker is keyed on
the gate script, `bug-db-shard.shs`, `sdn-seal-lib.shs`, `scripts/lib/host.shs`,
`config/check/sdn_seal_policy.sdn`, the marker library and 21 toolchain binaries, so
changing any of them (or upgrading git/sh/awk) invalidates it.

## Not fixed / not verified
- The selftest cost itself (fixture count, per-fixture git spawns) is unchanged.
- Per-fixture profile: see below (one run; spawn counts read from the script, not traced).
- Whether the marker survives a different checkout or user profile was not checked.

## Fix direction
Profile per fixture and cut spawns, or build the fixture repos once and share them; keep
every fixture (no weakened check). Any change to the gate inputs must be re-primed.

## Per-fixture profile (2026-12-16)
Instrumented copy outside the repo (a `date +%s` stamp around each `_expect`), one run, green,
2107 s (about 35 min). "scan" is `run_scan`; "setup" is the git commit and DB writes before it.

| fixtures | scan each | note |
|---|---|---|
| 1 (no transition, early PASS) | 17 s | about 5 spawns |
| 2-13 (full scans) | 104-156 s | 12 of 18 timed fixtures; about 1.5k s of the total |
| 14 (tracked symlink shard) | 105 s | |
| 15-18 (symlink decoy, non-ASCII symlink, `db/.sdn` decoy, directory named `*.sdn`) | 43-71 s | early abort, about one snapshot |

Totals: scans about 1880 s, setup about 200 s. Fixture 19 (bad range must ERROR) is not
timed and is cheap. Each process spawn costs about 2-3 s here, which fits 4 min of sys time
against 35 min of wall time. One full `run_scan` costs roughly 55-70 spawns by reading the
script (not traced): git about 10, awk 7, grep up to 8, find up to 6, sort up to 8, sed up to
4, plus two `sh bug-db-shard.shs merged` calls at about 10 spawns each.

## Spawn-reduction ideas (not applied; each keeps every fixture and assertion)
1. Cache the base snapshot by commit sha within one selftest process: fixtures 2-7 share one
   base, 8-10 another, and 15-18 reuse a base after `reset --hard`. Estimated saving 400-500 s.
2. Collapse each snapshot's validation (grep x4, sed x2, sort x2, find x2, cmp) into one awk
   pass plus one `find -printf`; about 8 spawns per snapshot.
3. Call `merged` as a function with the already-computed path list instead of `sh`; fold the
   `closed_ids` / `sort -u` / `comm` set operations into one awk; use one
   `git cat-file --batch-check` per scan. About 30-35 fewer spawns per scan.
Any change to the gate script invalidates the primed green marker (one cold run is needed
again) and must be reviewed so that no check is weakened (symlink, decoy, export-ignore
and no-follow checks all act on the tip snapshot).

## Fix applied (2026-12-18)
Updated `scripts/check/check-bug-close-evidence.shs` while preserving 100% of the 19 selftest
assertions and fail-closed gate semantics:
1. **`implicit_selftest_key()` batch hashing:** replaced the 27 per-file `host_sha256_file`
   spawns with one `host_sha256_batch "$@"` call (`scripts/lib/host.shs`) and shell parameter
   splitting, reducing key computation from 27 `sha256sum` spawns to 1.
2. **`snapshot()` consolidation:**
   - Removed the `( ... )` subshell wrapper and `$(...)` forks (`awk` flags, `find ! -type f`).
   - Merged the 4 `grep` checks and `sed`/`sort`/`cmp` name-list validation into the two `awk`
     passes (one on `git ls-tree` output, one on extracted `want.names` vs `got.paths`).
   - Spliced shard rows directly in the second `awk` pass instead of spawning
     `sh bug-db-shard.shs merged` (~12 spawns per snapshot). For unsharded snapshots, uses
     the extracted legacy DB directly without an extra copy/filter spawn.
3. **`run_scan()` consolidation:**
   - Removed the `( ... )` subshell wrapper and `$(path_problem ...)` subshell forks.
   - Folded `closed_ids` x2, `sort -u` x2, `comm -13`, and per-bug `evidence_for` spawns into
     one `collect_closed_evidence` `awk` pass.
   - Batched `git cat-file -e` checks into one `git cat-file --batch-check='%(objecttype) %(objectname)'`
     call across all valid candidate paths.
   - Added selftest-only (`_BUG_CLOSE_SNAP_CACHE_DIR`) base-snapshot caching keyed by merge-base
     commit SHA (unset in normal gate invocations) to eliminate 10 redundant base snapshots
     across fixtures 2-7, 9-11, and 15-18.
4. **`selftest()` setup spawn reduction:**
   - Replaced 3 `git config` spawns with a direct append to `.git/config` and 6 `git rev-parse HEAD`
     spawns with `.git/HEAD` ref reads (`_head_sha`).
   - Used `git commit -qam` (`_commit_tracked`) for tracked-file updates, dropped redundant
     `git add -A` after `git rm`, reused a single `git hash-object` blob for the 3 symlink
     fixtures, and redirected `_expect` output to a file instead of `$(run_scan ...)`.

## Verification (2026-12-18, Windows 11, Git Bash)
- `C:\dev\tool\Git\bin\sh.exe -n scripts/check/check-bug-close-evidence.shs`: exit code `0`.
- `sh scripts/check/check-bug-close-evidence.shs --selftest`: `selftest ok (19 fixtures)`, exit code `0`, **11.98 s** wall time (down from 39m 42s).
- Cold-marker implicit run (`SELFTEST_GREEN_MARKER_DIR="$(mktemp -d)" sh scripts/check/check-bug-close-evidence.shs HEAD~1..HEAD`): `PASS — 0 transition(s) checked in HEAD~1..HEAD, tracker rows unchanged`, exit code `0`, **12.78 s** wall time (down from 35m 50s).
