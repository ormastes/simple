# Trusted-base gate never scans a NEW `scripts/check/*.shs` added by the PR itself

Date: 2026-12-03. Lane: required check "Code Idiom & Structural Ratchet Gates".
Status: fixed 2026-12-03 for `local-shs-host-constructs` (#13911) and remaining local-tier tree checks (`local-no-global-git-config-write`, `local-stage2-build-input-app-dirs`). Found on `release/1.0.0` @ `2f163dc0ed2`.

## Symptom

A PR that adds a `scripts/check/*.shs` violating a tree-mode `local` row (for
example `local-shs-host-constructs`) passes its own required check. After it
lands, every later PR against `release/1.0.0` fails that row (count 0 -> 1),
though none of them touched the file.

## Incident 2026-12-03

- PR #13839 added `scripts/check/check-chrome-gpu-three-way.shs` containing an
  inline `$(uname -s)-$(uname -m)`. Its required check passed.
- After it landed, #13840 was the first PR seen failing `local-shs-host-constructs`.
- Fix PR #13849 could not pass its own check: the checker scanned the BASE copy
  of the script (still broken), not the fixed candidate.
- #13849 landed via owner admin merge as a documented BASE-failure exception.

## Reproduction

- Release tip `2f163dc0ed2` run alone: `local-shs-host-constructs` FAILs.
- Merge commit `0e661b3efc8` (with the fix): PASSes locally.

## Root cause

`scripts/check/run-trusted-base-gate.shs` runs the `local`-tier rows in a
trusted tree: it deletes the candidate's `scripts/check` and `config/check`
(`rm -rf` at ~line 378, selftest twin at ~136) and extracts BASE's copies. Only
`SHRINK_ONLY_BASELINES` data files are overlaid from the candidate
(`overlay_shrink_only_baselines`, ~line 400). Tree-mode rows therefore scan
BASE's `scripts/check`, so a file that exists only in the candidate is never
scanned, and a candidate fix to a BASE-broken file is never seen either.

## Impact

- New guard scripts bypass the host-constructs scan at PR time and break
  `release/1.0.0` for every subsequent PR.
- The fixing PR cannot go green by itself and needs an admin merge.

## Directions considered

- Scan the candidate's added `scripts/check` files with the BASE checker
  program, the way `SHRINK_ONLY_BASELINES` overlays candidate data.
- Run the host-constructs row against candidate content for paths that are
  absent at BASE.

## Fix (2026-12-03, branch `work/trusted-base-new-script-scan-20261203`)

- `run-trusted-base-gate.shs` exports every stage-0 regular `scripts/**.shs`
  and `config/**.shs` entry of the candidate index into a scratch data root
  (`export_candidate_shs_data`) and passes it to the dispatcher as
  `TRUSTED_GATE_CANDIDATE_DATA_ROOT`. Nothing in it is executed.
- `check-shs-host-constructs.shs` scans that root when the variable is set and
  no `--root` is given. The executed checker, the manifest and the baseline
  all stay BASE's, so a PR cannot weaken the checker or excuse itself.
- Selftest (`run-trusted-base-gate.shs --selftest`, 7 -> 12 fixtures, using
  the real checker): a new script with an inline `uname -s` FAILs; fixing a
  BASE-broken script PASSes; a candidate that neuters the checker to `exit 0`
  and adds a baseline row excusing its violation still FAILs, and the executed
  checker is byte-identical to BASE's blob. With the pre-fix checker the three
  new fixtures are red (rc 0 / 1 / 0 against expected 1 / 0 / 1).
- Replay through the launcher, using a synthetic BASE (incident base plus this
  fix, because the historical BASE carries the old checker) with the incident's
  exact delta on top:
  - #13839 (`3321d52c739..20586da6b96`): `local-shs-host-constructs` FAIL,
    `scripts/check/check-chrome-gpu-three-way.shs (0 -> 1)`.
  - #13849 merge (`2f163dc0ed2..ebf8a1e39be`): `local-shs-host-constructs` pass.
  - In both runs the only other red row was `local-nvme-fw-xc-elf-selftest`,
    which fails on this host because the cross-fixture builds are unavailable.
- Sparse CI clone: the required job checks out a sparse cone, so many
  `scripts/**.shs` entries are skip-worktree. Those are left out of the data
  root (the trusted tree does not materialise them either). Measured in a
  sparse clone (`scripts/check config/check` cone): 1,118 skip-worktree
  `scripts/**.shs` entries; a plain `checkout-index --stdin` of them dies, the
  filtered export writes 1,782 files and host-constructs PASSes on them.
  Fixture `data-sparse-entry-skipped` pins this.
- The second incident, `1d2d223eb63` (`check-slim-core-acceptance.shs`, then
  #13882), is the same class: inline `uname -s`/`uname -m` and `stat -c%s`.
- Bootstrap: the fix takes effect for PRs whose BASE already contains it. The
  PR landing it is checked by the old BASE launcher.

## Still uncovered (closed 2026-12-03)

- `export_candidate_shs_data` in `run-trusted-base-gate.shs` now exports
  `scripts/**.{shs,sh,spl}` and `config/**.shs` (stage-0 regular entries,
  skipping sparse skip-worktree entries).
- `local-no-global-git-config-write` (`check-no-global-git-config-write.shs`)
  now opts into `TRUSTED_GATE_CANDIDATE_DATA_ROOT` for `scripts/` while still
  scanning `src/` from `ROOT` (fail-closed if `TRUSTED_GATE_CANDIDATE_DATA_ROOT/scripts`
  is absent; `--root` overrides). `run-trusted-base-gate.shs --selftest`
  covers 6 new fixtures (12 -> 18) including `.shs`/`.sh` violations under
  `scripts/check/`, fixing a BASE-broken script, neutered-checker tamper
  rejection, and candidate `src/` violations.
- `local-stage2-build-input-app-dirs` (`stage2-build-input-app-dirs-check.shs`)
  Channel 3 now reads `scripts/check/lib` from `TRUSTED_GATE_CANDIDATE_DATA_ROOT`
  when set and no `--root` is given.
- Symlinked script entries are still not exported to the data root.
