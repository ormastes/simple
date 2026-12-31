# Concurrent release merges leave mismatched or duplicate SDN seals

- **ID:** `tracking_seal_drift_after_release_merge_2026-12-11`
- **Severity:** P2
- **Status:** CLOSED
- **Owner:** `scripts/check/sdn-seal-lib.shs`, `scripts/check/check-sdn-crc32-sealed.shs`, `scripts/vcs/pr-fix-land.shs`

## Root Cause & Fix Summary

Empty `.csm` sidecars were never rename-detected by `git merge-ort`, allowing concurrent reseals or rebases of the same `.sdn` file to merge cleanly while retaining both `.csm` sidecars (`MERGED_UNSEALED`). PR #17515 (`67a0c4adde3`) anchored every `.csm` sidecar with `seal-of <repo-relative path>`, turning concurrent reseals of the same `.sdn` into a deterministic `CONFLICT (rename/rename)` (`DIRTY` on GitHub, which `--admin` cannot merge). `scripts/vcs/pr-fix-land.shs` and `scripts/vcs/gh-pr-sdn-sync.shs` verify synthetic merge-tree seals, exact-stem sidecar isolation, base leases, and 1st-parent landed trees, while `.github/workflows/release-seals.yml` audits every published `release/1.0.0` SHA.

## 2026-12-19 Verification & Closure (L1-ci-scripts, `linux_aarch64_thor`)

- **Status:** `CLOSED` (`disposition=fixed` at `5e148303bae56e4b7d2a67a10274367f72cb6ee9`).
- `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD`: `PASS — 3083 sealed .sdn file(s) checked at HEAD, 0 stale` (`rc=0`).
- `sh scripts/check/reseal-sdn-crc32.shs --selftest`: `PASS — 9 fixture(s) checked, selftest only` (`rc=0`).
- `sh test/01_unit/scripts/pr_fix_land_seal_test.shs`: `PASS — 16 selftest fixture(s) passed` + `4` race/bypass landing cases passed (`rc=0`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/scripts/sdn_seal_merge_replay_spec.spl --mode=interpreter`: `2 total, 2 passed, 0 failed` (`rc=0`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/lib/nogc_sync_mut/database/csm_seal_spec.spl --mode=interpreter`: `13 total, 13 passed, 0 failed` (`rc=0`).
- Live `.github/workflows/release-seals.yml` push audits verified green on `release/1.0.0`. Server-side GitHub ruleset merge-queue serialization / raw owner-bypass policy remains tracked separately under TODO `#1288`.

- 2026-12-31 01:31 UTC: two seals again on release/1.0.0 at `a6a88bf53ae4` (Merge pull request #22631 from ormastes/work/reseal-carbon-l); outdated one removed, data unchanged.
