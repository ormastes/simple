# simple-restaurant: Phase 1 frozen handoff (legacy source retained until Phase 2)

Status 2026-12-16 (**Phase 1 frozen**; enforced by `push-frozen-migrated-sources`). No `.gitmodules` or tree-mode change, and legacy sources stay intact for Phase 1.

## Identity
- Canonical path (legacy frozen): `examples/06_io/restaurant_webapp` (`release/1.0.0` at `3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a`; declared submodule in `.gitmodules:32`, stored as `040000` tree).
- Destination canonical repo: https://github.com/ormastes/simple-restaurant (PRs `#1` & `#2`, `main` at `da1942b09f5044949f03b03fb06253f28d5972ab`).
- Owner: ormastes.
- License: Apache-2.0 (`LICENSE` added in destination; parent is Apache-2.0).
- Package manifest: `package.sdn` (`id: simple-restaurant`, `version: 0.1.0`).
- It is an application / test vehicle (`web_framework`, `http_server`, `database/sql`, SSR templates, sessions, CSRF, form validation, pagination), not a library: no exported API/ABI. Public surface = HTTP routes in `routes.sdn` (`/menu`, `/admin/login`; controllers Admin/Menu/Order/Delivery/Payment) and `app.sdn` (app name `simple-restaurant`, port 3001).

## Phase 1 Handoff & Standalone Verification (`2026-12-16`, `rc-1.0.0-rc.74` `linux-aarch64`)
- Reconciled upstream: `db/migrations.spl:247` (`MigrationRunner(db: db, migrations: [])`), removed stray nested `.gitmodules`, added `LICENSE`, `package.sdn`, `doc/08_tracking/README.md`, `.gitignore`, and `tests/standalone_workflow_check.spl`.
- Standalone SDK proof (`simple-bootstrap 1.0.0-rc.1`, `rc-1.0.0-rc.74`):
  - `bin/simple compile <standalone>/tests/standalone_workflow_check.spl --format=smf -o /tmp/.../restaurant_workflow.smf` -> **PASS** (`exit 0`, 73/73 modules through HIR/MIR/borrow_check/SMF, artifact `sha256: 0d251a44912942f4ee3ac0e103c71288a873f796239717fee99a119e9399133b`).
  - Deliberate failing mutation (omitting `tax_bps` arg in `compute_order_total(lines)`) -> **FAIL as expected** (`exit 1`, HIR lowering error).
- Phase 2 blockers (honestly retained):
  1. `models/*.spl` in both trees use pre-1.0 `std.database` (`Column`, `ColumnType`, 2-arg `Repository.find_where`) and `form_validation` (`Required`, `MinLength`, `MaxLength`) signatures (`rc-1.0.0-rc.74` HIR check fails on `models/menu_item.spl`).
  2. Phase-3b `native-build` requires checkout-local SCV inventory (`SCV-E-ADMISSION`) and Stage-4 full CLI (`simple run`/`test`) is not yet deployed on `linux-aarch64`.
  3. Parent integration spec `test/02_integration/app/restaurant_webapp_spec.spl`, `doc/06_spec/02_integration/app/restaurant_webapp_spec.md`, `scripts/check/use_target_resolves_baseline.txt`, and `scripts/check/raw_sffi_unsafe_baseline.tsv` must be relocated/pruned in the Phase 2 cutover PR after one RC observation cycle.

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
