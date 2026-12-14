# simple-restaurant: extraction readiness (prepare-to-extract only; nothing moved)

Status 2026-12-11. No directory moved, no `.gitmodules` or tree-mode change.

## Identity
- Canonical path: `examples/06_io/restaurant_webapp` (declared submodule in `.gitmodules:32`, but HEAD stores it as a normal tree, mode 100644, 39 files).
- Standalone repo: `../simple-restaurant.git` = https://github.com/ormastes/simple-restaurant (upstream HEAD `58d124e`, 39 files). The dir also holds a stray nested `.gitmodules` pointing at `git@github.com:ormastes/simple-restaurant.git`.
- Owner: ormastes.
- License: none in dir or upstream; parent is Apache-2.0.
- It is an application / test vehicle (web_framework, http_server, database/sql, SSR templates, sessions, CSRF, pagination), not a library: no exported API/ABI. Public surface = HTTP routes in `routes.sdn` (`/menu`, `/admin/login`; controllers Admin/Menu/Order/Delivery/Payment) and `app.sdn` (app name `simple-restaurant`, port 3001).

## Census of parent callers
No `.spl` imports it. References only:
- `.gitmodules:32-34`
- `test/02_integration/app/restaurant_webapp_spec.spl` (+ generated `doc/06_spec/02_integration/app/restaurant_webapp_spec.md`): file-content assertions on `main.spl`, `app.sdn`, `routes.sdn`, `db/migrations.spl`. It breaks if the dir becomes a submodule that is not checked out.
- docs: `doc/01_research/local/simple_erp.md:11`, `doc/04_architecture/simple_erp.md:61`, `doc/03_plan/release/1.0.0/simple_completion_plan_2026-12-08.md:159`
- Related, different trees: `test/03_system/app/enterprise/restaurant_vertical_spec.spl`, `examples/12_business/simple_erp/ubs_test/restaurant_lane_spec.spl`.

## Build / run / test
```
bin/simple run examples/06_io/restaurant_webapp/main.spl     # http://localhost:3001, admin / admin123
bin/simple test test/02_integration/app/restaurant_webapp_spec.spl
```

## Baseline results (real; `bin/simple.exe` = Rust bootstrap seed, built 2026-12-07)
- `restaurant_webapp_spec.spl`: `outcome=ERROR declared>=43 executed=0 passed=0 failed=0`
- `restaurant_vertical_spec.spl`: `outcome=ERROR declared>=7 executed=0`
Cause for all: the seed rejects current stdlib (`unknown decorator @representation_boundary on function file_read_borrowed_bytes`); `bin/simple test` fails earlier with the same error at `src/app/test_runner_new/test_runner_client.spl:9`. No pass/fail baseline is obtainable until a binary that knows that decorator is deployed. The app itself was not launched.

## Intended integration mode: pinned submodule
Reason: the standalone repo exists and is content-identical (below); it is a leaf application with no importers, so pinning costs nothing and removes 39 files from the monorepo. To handle: the one integration spec reads files by path, so CI must check out submodules or the spec moves into the standalone repo; remove the nested `.gitmodules`. Preconditions before converting to a gitlink: working binary for a real baseline, spec relocation decision, LICENSE, owner approval.

## Diff vs standalone repo
Identical file list (39 vs 39, excluding this PROJECT.md; parent-only none, upstream-only none). Committed blobs are LF (`.gitattributes` sets `eol=lf`); CR appears only in a Windows worktree checkout, so the comparison was CR-normalised. Content is identical for all 39 files.

Extraction blockers (observed 2026-12-11): (1) no LICENSE in dir or upstream; (2) `restaurant_webapp_spec.spl` reads files by path, so a gitlink needs submodule checkout in CI or spec relocation; (3) stray nested `.gitmodules`; (4) no executable baseline (seed rejects `@representation_boundary`). Pin target if extracted today: `58d124e`.
