# Native object cache: the text of PATH is in the key (2026-12-23)

Phase 3 build by rc.78 (source 780272508af), stopped by a host out-of-memory kill and
started again on the same source. None of the 1,572 finished objects was used again.

- Before: scope sb3de0a9, started with `systemd-run --setenv=PATH="$PATH"` (PATH of a shell).
- After: scope se585165, started without it (PATH of the systemd user manager).
- Both closure requests: same revision, commit, tree, selection.v1, alias-map.v2 and compiler digest.

Probe: rc.78 native-build, 4 modules, file workers, `--threads 2`, default backend,
cold inventory at each start, one cache directory, builds in this order.

| build | PATH | inventory generation | projected environment | scope | objects |
|---|---|---|---|---|---|
| p1 | A | 11 | a4925ae6 | s16d1977 | 4 written |
| p2 | A | 12 | a4925ae6 | s16d1977 | 4 used again (write times unchanged) |
| p3 | A + `:/opt/ck-extra` (directory does not exist) | 13 | 903b143e | se880b80 | 4 written |
| p4 | A | 14 | a4925ae6 | s16d1977 | 4 written again |

- p2: a new inventory generation does not cost the objects. The projection of the file
  workers drops the generation and the inventory digest.
- p3: a PATH entry that does not exist rebuilds everything.
- p4: going back to the first PATH rebuilds too. `build_cache.sdn` holds one row for
  each source path, and p3 replaced the rows of p1. In the Phase 3 cache the restart
  replaced 53 of 1,572 rows (1,519 left), one for each object it wrote.
