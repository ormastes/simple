# ERP reconciliation: embedded `examples/12_business/simple_erp` vs `ormastes/simple-erp` (2026-12-11)

Recommendation only; no source was moved. Method: `git ls-tree -r HEAD` blob hashes on both sides
(embedded at release/1.0.0 `a9d25f5793cf`, upstream HEAD `420d1b3`, 2026-07-03, 22 commits).

## Counts
| Metric | Embedded | Upstream |
|---|---|---|
| Tracked files | 82 | 67 |
| `*_spec.spl` files | 28 | 21 |
| Lanes in `src/lanes` | 13 | 6 |

- Common paths: 66 (30 byte-identical, 36 differing).
- Embedded-only: 16. Upstream-only: 1 (`doc/business_framework_guide.md`).

## Embedded-only (16)
`src/erp_suite.spl`, `src/report/financials.spl`, lanes `accounting hr inventory manufacturing project purchasing support`,
and their 7 specs `ubs_test/{accounting,hr,inventory,manufacturing,project,purchasing,support}_lane_spec.spl`.
These are the back-office lanes; upstream has only clinic, crm, market, reservation, restaurant, sale.

## Differing common paths (36)
src/kernel 8, src/dimensions 8, src/lanes 6, src/framework 3, src/web 2, src/units 1, src/report 1,
src/catalog.spl, README.md, doc/production_plan.md, doc/unified_business_suite_mdsoc.md,
ubs_test/{crm_lane_spec,sale_lane_spec}.spl, ubs_test/FILE.md.
Upstream's last commit is five months older than the embedded copy, so differences are
expected to be embedded-ahead drift; the single upstream-only file is a docs addendum.
Direction of each hunk was not reviewed (hash comparison only).

## Parent references outside the subtree
`git grep simple_erp` outside the subtree finds ~46 files under `test/` (enterprise_* unit specs under
`test/01_unit/lib/nogc_sync_mut/`, http_server specs, `test/03_system/app/enterprise/*`, `test/01_unit/app/stats/inventory_v2_spec.spl`),
plus `doc/03_plan/sys_test/simple_erp.md`, `doc/04_architecture/simple_erp.md`, `doc/05_design/simple_erp.md`,
generated `doc/06_spec/**` mirrors, and `scripts/check/directory_fanout_baseline.txt`.
These couple the main repo's stdlib enterprise code and tests to ERP; not all are imports (string match).

## Business lanes by side
Both: clinic, crm, market, reservation, restaurant, sale.
Embedded only: accounting, hr, inventory, manufacturing, project, purchasing, support.
Upstream only: none.

## Recommendation
- Owner: the main repo (embedded copy) as source of truth. It is a strict superset in lanes and specs,
  newer, and is what parent tests, docs and the fan-out baseline already reference.
- Integration mode: keep embedded canonical; make `ormastes/simple-erp` a published mirror
  (one-way subtree split/export from the embedded path, e.g. `git subtree split`), after porting the
  one upstream-only doc (`business_framework_guide.md`) and a human review of the 36 differing files
  to confirm no upstream-only fixes exist.
- Why not the reverse (submodule): 13 lanes and 7 specs live only here; parent specs reference it, so a
  submodule would split test ownership and add a pin-bump step to every lane change.
- Why not leave diverged: upstream is stale (2026-07-03); two copies invite the stale-snapshot rewind class.
- Open item: confirm with the owner whether upstream has external consumers before archiving it.
