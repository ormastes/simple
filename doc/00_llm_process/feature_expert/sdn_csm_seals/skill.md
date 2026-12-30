# SDN .csm sidecar seals (feature expert)

A sealed data file `dir/X.sdn` has ONE sibling `dir/X.<algo>_<lowercase hex>.csm`
(PR #6468). The hash covers the LF-normalized content (every CR dropped), so CRLF
checkouts verify. Replaces the in-file `#sdn-crc32:` header (still accepted as LEGACY).

- Algorithms: `crc32` (8 hex), `xxh3` (16, default), `blake3` (64).
- Policy: `config/check/sdn_seal_policy.sdn` (`seal_policy |glob, algo|`, first match wins).
  A `.csm` whose algo differs from the policy is RESEAL_NEEDED (gate FAIL).
- States (`csm_judge`): OK | CORRUPT (mismatch/odd tag) | MERGED_UNSEALED (>1 sidecar after a
  merge) | MISSING | LEGACY. Loader (`src/lib/nogc_sync_mut/database/csm_seal.spl`) fails closed.
- Shell twin: `scripts/check/sdn-seal-lib.shs` (`csm_hash_hex`, `csm_hash_batch`, `csm_seal_file`).
  Native `xxhsum -H3` / `b3sum` preferred, else `bin/simple run src/app/hash/main.spl --xxh3 --lf`.
  Every hasher is KAT-checked on empty input. xxhsum prints three dialects (GNU
  `XXH3_<hex>  stdin`, bare hex, BSD `XXH3 (stdin) = <hex>` as in Ubuntu 24.04's 0.8.2); all parsed.
  Verified byte-identical native vs CLI (xxhsum 0.8.4: bug_db, test_db, CRLF copy, 1-byte, 100 KB).
- Reseal: `sh scripts/check/reseal-sdn-crc32.shs <file.sdn>` writes the one new sidecar and deletes
  every other (collapses MERGED_UNSEALED, also across algorithms). Merge conflicts on bug_db:
  union rows, delete all `bug_db.*.csm`, reseal, `git add` both. Writers (bug-claim, tracking
  sync, Simple writers) reseal on write; `scripts/vcs/gh-pr-sdn-sync.shs` reseals the merged tree.
- Gate: `scripts/check/check-sdn-crc32-sealed.shs --rev <sha>`; use `--no-selftest` in loops.
  CI installs xxhsum; blake3 selftest fixture is skipped (NOTE) when no b3sum/CLI exists.
- Windows: works with `MSYS_NO_PATHCONV=1` (temp dirs and tool root use native `C:/` spelling).
- Anchor (2026-12-15): every sidecar holds the fixed line `seal-of <repo-relative path>`
  (`csm_anchor` / `csm_anchor_rel` / `csm_anchor_text`; repo root = nearest ancestor with
  `.git`); readers ignore content, the inspector checks the path. Same bytes on every reseal
  = exact git rename, so two branches resealing one file meet as `CONFLICT (rename/rename)`
  on merge, rebase or cherry-pick. GitHub does not reliably refuse it (#20533, #20649, #20655 landed with
  both seals): run `git merge-tree --write-tree <live base> <head>` right before merging, exit 1 = sync first. Empty sidecars
  were never rename-detected and merged clean to two stale seals (PR #17499 -> #17505); all
  2,900 were filled in place in the same change. Resolve with `gh-pr-sdn-sync.shs` or
  `pr-fix-land.shs`. Traps: `jj rebase` merges by path (no rename detection; not measured
  here); never shell-glob a seal pathspec (an index-only stage-1 seal is not on disk) -
  pass the glob to git quoted.
- Blank line between tables (2026-12-25): `SdnDatabase.load` splits a file at empty lines only, so a
  table header glued to the row above it is read as a row: the file does not load (fewer fields than
  the table above has columns), or silently loses a table, under a correct seal
  (`todo_db.sdn`, 2026-12-24). The gate reports it as `UNLOADABLE`, `reseal-sdn-crc32.shs` refuses to
  seal it, and both row mergers (`sdn-rows-merge.shs`, `pr-fix-land.shs`) put the line back. One rule,
  `csm_glued_tables` in `sdn-seal-lib.shs`; a line with only spaces does not separate tables.
- Required PR job (2026-12-25): `--range <base>..<merge>`, so drift already on the base is a NOTE there and
  no longer stops every open PR; `release-seals.yml` and the extended job (`--rev`) still fail for it.
  The todo seal count (`check-todo-seal-sidecar-count.shs`) runs there only when the merge changes
  `todo_db.sdn` or a seal beside it; the todo id check stays on the whole merge.
- Published commits (2026-12-25): `release-seals.yml` keeps one running and one pending run per branch;
  `release-seals-range.shs` judges every first-parent commit since the last successful run. A red
  commit that a later one repaired is a warning; a red head or an unchecked commit fails the run.
  After a forced push the run is an ERROR until a manual run gives the new base.
  A manual run with the `base` input skips a commit that can never be checked.
  `check-sdn-crc32-sealed.shs --cache <private dir>` hashes a blob once per run (key: blob id, path,
  seal name; good verdicts only).
