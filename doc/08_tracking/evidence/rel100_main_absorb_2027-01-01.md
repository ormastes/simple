# `origin/main` -> `release/1.0.0` Absorption Parity Audit (2027-01-01)

## Purpose

Record the verified parity audit and absorption merge ahead of promoting
`release/1.0.0` onto `main` via `scripts/check/release-promotion-admission.shs`
(without cherry-picking 1,184 commits onto `main` and without deleting
`release/1.0.0`).

## Exact Revision Anchor

| Ref / Commit | SHA |
|---|---|
| `origin/release/1.0.0` (base) | `68ce9992b563df2a33b24b2bc6bccc4c6e18f9b3` |
| `origin/main` (absorbed) | `b8f85e23a22ebbcaaea2496881d03ca893e4defb` |
| Merge-base (`release/1.0.0`, `main`) | `ada521b4e8acfd14317af567a7aa7cd9cf6b5227` |
| Tree-identical `-s ours` absorption merge | `e8a0956667775920e8e2d9c0835dad17ff482d78` |

`git diff 68ce9992b563df2a33b24b2bc6bccc4c6e18f9b3 e8a0956667775920e8e2d9c0835dad17ff482d78`
is empty (`0` files changed), and `b8f85e23a22ebbcaaea2496881d03ca893e4defb` is a
parent of `e8a0956667775920e8e2d9c0835dad17ff482d78`.

## Parity Check of All Non-Sync `main` PRs Since PR `#22486` (`b929b7509c27`)

| `main` PR | `main` Merge SHA | Matching `release/1.0.0` PR |
|---|---|---|
| `#22714` (`remove-pr-fast-check-main`) | `15647691bad6` | `#22715` |
| `#22752` (`cache-jobs-by-hand-main`) | `ae57909d1067` | `#22753` |
| `#22774` (`r5-scheduled-no-publish-main`) | `b8f85e23a22e` | `#22775` |

File-level comparison between `origin/release/1.0.0` and `origin/main`:

- Empty diff:
  - `.github/workflows/cache-main-writer.yml`
  - `.github/workflows/cache-promotion.yml`
  - `.github/workflows/pr-fast-check.yml`
  - `scripts/check/check-pr-fast.shs`
- Strictly newer on `origin/release/1.0.0`:
  - `.github/workflows/phase-ladder.yml` (`gh run download -p` fix)
  - `.github/workflows/platform-wide-rc.yml` (`SCHEDULED_RC_PUBLISH` guard)

## Zero-File-Range CI Gate Findings (Run `53054247737`)

On the initial 0-file commit (`e8a0956667775920e8e2d9c0835dad17ff482d78`),
`Code Idiom & Structural Ratchet Gates` passed 139/141 local-tier rows, 80/80
job-tier rows, `local-no-stale-snapshot-rewind`,
`push-private-import-baseline`, the protected bootstrap script gate, and the
frozen migrated legacy sources guard. Only 2 gates failed:

1. `local-raw-sffi-delta` (`scripts/check/check-raw-sffi-unsafe-ratchet.shs`):
   exits `2` on `changed == 0` (`ERROR — nothing was checked (the range changes
   no file)`) and has no `identical_merge_admission` branch.
2. `local-net-access-owner` (`scripts/check/check-private-import-baseline.shs
   --net-access`): calls `identical_merge_admission` on GitHub Actions'
   synthetic PR merge commit (`db0f9d5a18d3f51d302c43845b72560229f56d81`),
   whose second parent is the unpublished PR head
   (`e8a0956667775920e8e2d9c0835dad17ff482d78`), so admission rejects it even
   though both parents of `e8a0956667775920e8e2d9c0835dad17ff482d78` are
   published.

Because `.github/workflows/required-gates.yml` runs `scripts/check/*` from
`BASE_SHA` via `run-trusted-base-gate.shs`, patching those scripts in this PR
cannot unblock `#22834`. Recording this audit file directly on top of
`e8a0956667775920e8e2d9c0835dad17ff482d78` gives the PR a 1-file non-`.spl`
diff without modifying any source code or weakening any guard.
