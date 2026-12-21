# Diagnosis 03 — copied-cache lineage seal + read-only active tree

Date: 2026-12-21 (lane wb-a), runs retry3/retry4 from short root D:/wb.

## retry3 (20:01-20:29): `bootstrap-cache-error: prior directory is not sealed nonsymlink evidence`

`bootstrap-cache-lineage.shs:97` archives a *prior* cache directory only after
`bootstrap_cache_sealed_tree_validate` proves every entry is a non-reparse,
read-only file (Windows: PowerShell attribute scan). The P1/P2 caches copied
from the deep worktree (plain `cp -R`) lost the read-only (sealed) attributes,
so lineage archiving refused. Root cause is environmental (attribute loss in
copy), not a product bug.

## retry4 (20:35): `Permission denied` writing bootstrap-build-progress.events

`chmod -R a-w` on the copied trees satisfied the seal check but also made the
*active* storage tree read-only, and the run aborts at init writing progress
events. Correct handling would seal only archived prior-attempt directories,
never the live cache — a partial-seal redo was not attempted because the
2.5 h lane budget was exhausted at this point.

## Net state

- P1 (Rust seed): built and frozen twice (deep run ~18 min; short-root run
  ~17.5 min, immutable generation `af2d14425a...-432b8ec...`).
- P2 compile: 1832/1832 modules, 0 failed, in the deep run.
- P2 admission: blocked by Diagnosis 02's path-length defect (the short-root
  rerun never reached the sanity link again within budget).
- Follow-up: on D:/wb, rerun
  `sh scripts/bootstrap/bootstrap-windows.sh --full-bootstrap --stop-after-stage2
   --defer-stage2-compiler-tests --jobs=half` after sealing only
  `.simple/storage/build/bootstrap/stage3/**/stage2-native-cache` (and any
  other *prior-attempt* dirs) read-only; expect cache reuse (~5 min) then the
  sanity link that Diagnosis 02 unblocked.
