# Trusted-base gate never scans a NEW `scripts/check/*.shs` added by the PR itself

Date: 2026-12-03. Lane: required check "Code Idiom & Structural Ratchet Gates".
Status: open. Found on `release/1.0.0` @ `2f163dc0ed2`.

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

## Possible directions (not implemented)

- Scan the candidate's added `scripts/check` files with the BASE checker
  program, the way `SHRINK_ONLY_BASELINES` overlays candidate data.
- Run the host-constructs row against candidate content for paths that are
  absent at BASE.
