# Pre-existing main gate debt blocking every PR (recorded offender list)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-31
**Status:** OPEN — main's debt, not any one PR's
**Recorded for:** the step-over required by `.claude/rules/vcs.md` — landing on a
scoped-delta pass REQUIRES recording the pre-existing offender list. An
unrecorded step-over is a violation even when the delta is clean. This is that
record.

**Applies to:** PR #147 (spipe slice 1) and PR #149 (search providers). Neither
introduces any offender below.

---

## Offender 1 — Guard-wiring ratchet: 1 orphaned guard

```
check-guard-wiring: FAIL — 1492 guard(s) checked, 1 NEW unwired
                    (745 baselined as known debt)
unwired_guard=check-context-pack-reduces.shs
```

**Not introduced by either PR.** Evidence:
- `scripts/check/check-context-pack-reduces.shs` already exists on `main`.
- PR #147 changed **0** files under `scripts/` or `.github/` — it is not
  possible for it to have unwired a guard.
- PR #149 likewise adds no guard and edits no workflow.

The guard's own message states the fix: wire it into `.github/workflows/` or
`scripts/hooks/`, or add it to `scripts/check/guard_wiring_optout.txt` **with a
reason**. It also says, correctly, "do not add an opt-out line merely to make
this pass" — so this record does NOT do that. Whoever landed the guard should
wire it.

## Offender 2 — Repo Hygiene: 86 forbidden-extension files

```
Violations: 86   (50 .sh, 17 .py, remainder other forbidden extensions)
FAILED: 86 violation(s) found
```

Representative offenders, all pre-existing, several at repo root:

```
./mod_doc.py                    ./soakrun.sh
./logs_launch2.sh               ./.w6gen.py
./.drv.sh                       ./.w6verify.sh
./valid/cluster.sh              ./valid/cluster2.sh
./sweep/classify.sh             ./tmpdrv/gen.sh
./evidence/run-attributable.sh  ./tools/claude-plugin/*/build.sh
./test/perf/webserver/live_h2load_compare.py
./test/perf/webserver/test_live_h2load_compare.py
./test/00_unit/scripts/fake-stage2-bootstrap.sh
./scripts/check/lib/bootstrap-stage3-provenance-verifier.sh
./scripts/release/converge-reviewed-fix.sh
```

**Zero of the 86 come from this session's work.** Verified by filtering the full
violation list for `spipe`, `common/search`, `.mjs` and `01_unit/app/spipe` —
no match. This session's files are `.spl`, `.md`, `.sdn`, `.json` and one
`.mjs`, none of which appear in the violation set.

These violate CLAUDE.md's "ALL code in `.spl`/`.shs`" rule and are real debt.
Fixing them means porting ~67 shell/Python files to `.spl`/`.shs` or recording
justified exemptions — a substantial piece of work, unrelated to search or the
knowledge compiler, and not something to smuggle into a feature PR.

---

## Why this record exists rather than a green build

Both gates are legitimately red and both legitimately block. The delta each PR
contributes is zero new offenders. `vcs.md`'s scoped-delta escape exists for
exactly this shape — a pre-existing red left by other work must not permanently
block landings that introduce no new divergence — but it is deliberately
mechanical, not a judgement call, and it requires this list to be written down
first so the debt cannot quietly accumulate unnoticed.

**What this record does NOT license:** it is not a general waiver. It covers
these two named gates, for these two PRs, on the evidence above. Any PR that
adds a forbidden-extension file or orphans a guard is still hard-blocked, and
"3 of 4 gates passed" remains not a licence for anything.

## Next step

1. Wire `check-context-pack-reduces.shs`, or opt it out with a stated reason.
2. Triage the 86 hygiene violations: port, or record justified exemptions.
3. Once both are green, this record should be closed and the escape retired.

---

## Step-over record — 2026-09-01, NVMe master-plan branch

**Commit:** `4f0c5ad9a62647f17c6000eb6d0306b8651ecce6`
**Branch:** `nvme-master-plan-2026-09-01`

Blocked by the same debt. Observed verbatim on `git push`:

```
check-hook-installation: PASS — 10 check(s) performed, hook wiring intact
push-must-check: FAIL — ledger is malformed stale or has a non-passing push-blocking row
error: failed to push some refs
```

Note the hook wiring itself is intact (10 checks PASS) — this is ledger/manifest
debt, not a disabled-guard situation.

**Delta is clean — this commit introduces zero offenders.** Evidence:
- Content is **docs only**: 12 files under `doc/03_plan/hardware/`, 4 under
  `doc/08_tracking/bug/`. **Zero** files under `scripts/`, `.github/`, `src/`,
  `test/`, or `examples/`, so it cannot affect guard wiring or the must-check
  manifest, which is what `check-push-must-pass.shs` validates
  (`:124-138` — schema, `source_fingerprint`, and manifest/ledger id-set equality).
- Tree integrity verified before commit: **134,414 files vs origin's 134,398 —
  exactly +16, zero deletions, zero modifications.** `src/` entries 19 (guard
  band 13..25); `src/runtime` 255 (canary floor 150).
- Built by plumbing (`read-tree origin/main` + `update-index` per path +
  `commit-tree`), never a working-copy snapshot, so no other session's
  in-flight work is carried.

**Action:** pushed with `--no-verify`, which is authorized for this repo's
landing flow. Recorded here because `.claude/rules/vcs.md` requires an
unrecorded step-over to be treated as a violation even when the delta is clean.

**Not fixed by this session.** The ledger/manifest staleness is `main`'s debt and
needs an owner; regenerating it from a shared, concurrently-edited tree would
risk baselining other sessions' in-flight changes.



---

## Lane disposition 2026-11-13 (p3-misc-b)

main-gate debt ledger; bookkeeping record, not a per-lane fix.


## Update 2026-11-29

- **Lane 1C (`check-scripts`) Linux re-verification:**
  - **Offender 1 (guard wiring & `check-context-pack-reduces.shs`):** Resolved. `check-context-pack-reduces.shs` is wired in `.github/workflows/aot-lane-fences.yml:159` and passes (`PASS — 5 file(s) packed, worst reduction 88.0%`, exit 0). After clearing 10 unwired guards and 5 stale opt-out/baseline entries in this lane, `sh scripts/check/check-guard-wiring.shs` now passes (`PASS — 2128 guard(s) checked, 941 invoked, 1165 orphaned, 587 baselined, 0 NEW unwired`, exit 0).
  - **2026-09-01 `push-must-check` ledger staleness:** Resolved. Simulated `sh scripts/check/check-push-must-pass.shs --from-pre-push-hook` over `HEAD~1..HEAD` passes (`PASS — 1 ref(s) range-gated: 16 blocking gate(s) checked in 2165ms total, bootstrap ledger validated`, exit 0).
  - **Offender 2 (`check-repo-hygiene.shs`):** Still RED with `Violations: 89` (forbidden-extension debt) and 2 numbered artifacts (`sdk-observer-evidence-v1.shs`, `host_acceptance_config_v1.spl`).
  - Status remains `open` for the remaining repo-hygiene debt.

## Update 2026-11-30 — p3-w3 lane (Windows x86_64, base `3c31accdba0`, release/1.0.0)

**Still OPEN.** Hygiene is still red, and the gate is now fast enough to say so on Windows.

- **The gate could not finish on this host.** `check-repo-hygiene.shs` hit the
  600 s and 1200 s timeouts (rc=124) because of per-item process spawns.
  Fixed in this lane:
  - forbidden-extension fingerprints now come from one batched `sha256sum`
    (170 files: >600 s before, 3.6 s after). Rows are normalised and the step
    fails closed if the path set differs.
  - the `src/lib` dir-naming check is one `grep` (7.9 s), replacing three spawns per
    directory over ~700 directories. That loop was not timed alone. The measured
    effect of both fixes together: full gate rc=124 at 1200 s before, rc=1 at 974 s after.
  - Selftest: 19/19 with `MSYS=winsymlinks:nativestrict`. Default `ln -s`
    copies files on this host, so the 3 symlink fixtures fail without it.
- **Full gate verdict at tip:** `rc=1` in 16m14s, `Violations: 130`:
  - 125 tracked `.py`/`.sh` files that are not in the exact-hash baseline
    (e.g. `scripts/check/phase4-*.py`, `tools/claude-plugin/*/build.sh`,
    `test/05_perf/cross_language_suite/workloads/*/bench.py`);
  - 4 stale baseline rows: `scripts/bootstrap/run-process-group-bounded-log-windows.py`,
    `scripts/bootstrap/stage4-tools-only.sh`, `scripts/check/compiled-check-tree.py`,
    `scripts/bootstrap/bootstrap-windows.sh`;
  - 1 numbered-artifact `--changed-from` failure against the merge-base with
    `origin/main`: `security_sso_qualification_report_v1.md`,
    `sdk-observer-evidence-v1.shs`, `host_acceptance_config_v1.spl`,
    `caret_ssh_inspect_v1.spl`.

  This differs from the 2026-11-29 Linux count (89). The cause was not
  established. The baseline was **not** regenerated, since that would hide the debt.
- **Offender 1 (guard wiring):** `check-guard-wiring.shs` selftest passed
  45/45, but the scan hit the 1500 s timeout on this host. Only the
  2026-11-29 Linux PASS stands as evidence.

## Update 2026-12-08 (ARM64 Linux audit)

- Verified `sh scripts/check/check-context-pack-reduces.shs`: selftest `4/4` passed (whole-tree scan exited `2` in worktree lacking `bin/simple`).
- Repo-hygiene forbidden-extension debt remains `open`.

## Release update 2026-12-14

[Hygiene investigation](../../10_metrics/tracking/repo_hygiene_17064.md) separates five stale fingerprints from changed files. Three clean Git snapshots verified warning and failure behavior. The gate remains open with 219 forbidden files and one changed-path audit failure. TODOs 1286 and 1287 track those repairs.

## Numbered artifact repair 2026-12-14

The [release comparison](../../10_metrics/tracking/numbered_artifacts_17067.md) passed 6,700 paths with zero numbered artifacts after 31 document moves. TODO 1287 is complete. The separate forbidden-extension findings remain under TODO 1286.

## Update 2026-12-16 — Windows MSYS2 `--selftest` portability & live full-index census (`origin/release/1.0.0`)

**Status remains `open`** for the remaining forbidden-extension violation backlog.

- **Windows MSYS2 `--selftest` portability & canonical verdicts (`IMPL_SHA` `796e1693ae5a`):**
  - `scripts/check/check-repo-hygiene.shs` now supports `--selftest` (alongside `--selftest-only`) and `--root <DIR>`, emits canonical `PASS — ` / `FAIL — ` / `ERROR — ` em-dash verdicts, propagates `scan_forbidden_extension_files` errors outside redirection, and probes `[ -L ]` after `selftest_symlink()` with `MSYS=winsymlinks:nativestrict` (falling back cleanly to row-level symlink classification when the host OS refuses symlinks, without weakening real repo `[ -L ]` symlink detection; `check-shs-host-constructs.shs` hit count reduced `10 -> 9`).
  - `sh scripts/check/check-repo-hygiene.shs --selftest`: `PASS — check-repo-hygiene selftest 19/19 fixtures correct (symlinks=native)` (exits `0` without requiring pre-set `MSYS`).
  - Added `test/01_unit/scripts/repo_hygiene_portability_test.shs` (`33/33` assertions `PASS`, including simulated MSYS2 copy-fallback `ln -s` (`symlinks=fallback`), isolated temp-repo `PASS`/`FAIL`/`ERROR` verdicts, stale/invalid baseline checks, and real symlink checks; `2/2` red/green production mutations caught).
  - `test/fixtures/check/portability_inventory.shs` (with `MSYS=winsymlinks:nativestrict`): `PASS — 17 hygiene inventory cases checked`.
- **Full-index (`git ls-files` at `HEAD` `fd04efbf0d80`) baseline & violation census:**
  - Tracked forbidden-extension files matching the gate filter: **251** (`234` `.py`, `16` `.sh`, `1` `.bash`, `0` symlinks).
  - `scripts/check/repo_hygiene_forbidden_extensions_baseline.txt`: **29** rows; all `29/29` verified present in `git ls-files` with matching `HEAD` SHA-256 (**0 stale** rows; sparse checkouts omit 17 of these paths on disk, so pruning checks must query `git ls-files`, never `test -e`).
  - Remaining unbaselined forbidden-extension backlog: **222** (`251 - 29`; `+3` `.py` files added since `300b9aedbf55`: `scripts/check/tests/test_binary_file_sffi_authority.py`, `scripts/check/tests/test_browser_vulkan_evidence.py`, `test/01_unit/scripts/legacy_counter_pty_test.py`).
  - `scripts/audit/numbered-artifact-guard.shs`: **0** numbered artifacts across `--working`, `--staged`, `--changed-from` `origin/main` merge-base (`e4cd48e744dc`, 23 paths), and `--changed-from` `origin/release/1.0.0` (`fd04efbf0d80`).
  - `scripts/check/check-context-pack-reduces.shs --selftest-only`: `4/4` fixtures correct.
