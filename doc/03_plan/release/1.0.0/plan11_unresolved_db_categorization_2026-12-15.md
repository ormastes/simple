# Simple release/1.0.0 — Unresolved Tracking DB Categorization (Plan 11)

**Baseline:** `release/1.0.0` @ `6598a4f3330` (synced 2026-12-15).
**Ledger:** [plan11_unresolved_db_categorization_2026-12-15.sdn](plan11_unresolved_db_categorization_2026-12-15.sdn)
**System test:** `test/03_system/app/tracking/feature/tracking_db_categorization_spec.spl`
**Parent plan:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

## Scope

After Plan 9 classified the 342 unclassified records, the canonical tracking DBs
on `release/1.0.0` still held **1,117 unresolved records with `applicability =
unknown`**: 466 bugs, 530 TODOs, 121 features, and 1 task. Closed historical
bugs (2,677) remain untouched. This wave categorizes the **340 unresolved P0/P1
records** (126 bugs, 138 TODOs, 75 features, 1 task) first, following the Plan 9
U0–U4 rubric.

## Method and tooling

1. **Batch classification CLI (`REQ-TRK2-014`):** added
   `simple tracking classify --batch <ledger.sdn> [--dry-run] [--skip-claimed]`
   in `src/app/tracking/cli_mutate.spl`. It validates every row up front with
   `tracking_policy_classify` and `tracking_policy_validate_scope`, checks live
   ownership, and writes each tracker once via `BugDatabase.save()` (dirty
   shards only) or `batch_write_side_tables_preserving_bytes()` with `.csm`
   resealing. Without `--skip-claimed`, any active claim aborts the batch before
   writing; with `--skip-claimed`, claimed records are held byte-identical.
2. **Parallel domain lanes:** the 340 records were partitioned into 7 disjoint
   domain lanes (compiler frontend, compiler backend/JIT/interpreter, runtime &
   core lib, SimpleOS/platform, bootstrap/testing, developer tools/docs, and
   features). Each lane verified the owning source/test path on disk and
   recorded applicability, component, work kind, confidence, selectors, and
   review evidence.
3. **SPipe gate:** `tracking_db_categorization_spec.spl` covers the primary
   mixed bug/TODO apply workflow, dry-run byte preservation, and fail-closed
   refusal of missing platform selectors and active claims.

## Results and distribution

- **340 records** classified in the ledger (336 `reviewed`, 4 `candidate`;
  0 `unknown` components): **241 applied** (`bug=74`, `todo=91`, `feature=75`,
  `task=1`) and **99 held untouched** because they carry active claims in the
  Bug DB. Their proposed classifications remain in the ledger for their claim
  owners.
- Gates: `.csm` seal check (0 stale across 2,891 files), unique ID checks
  (4,739 bug rows, 1,211 TODOs), and bug-shard table shape (21 pre-existing
  baseline rows, 0 new) all pass. `simple tracking check` reports only the 4
  pre-existing `release/1.0.0` baseline errors outside this cohort.
- Categorization is **not closure**. No source fixes, hardware operations, or
  acceptance closures were performed; receiving leads must still run the
  original acceptance on an admitted artifact for their environment.

## Local RC toolchain deployment

- Downloaded and SHA-256 verified `simple-bootstrap-1.0.0-rc.71-x86_64-pc-windows-msvc.spk`
  (Phase 4 full CLI; `--version` rc=0) and `simple-tools-1.0.0-rc.76.1-windows-x86_64-msvc.tar.gz`
  (`simple_test_runner.exe`, MCP/LSP/tools). The generic `rc-1.0.0-rc.76`
  Windows `.spk` requires an absent `libunwind.dll` on this host; the MSVC P4
  `rc.71` package runs cleanly.
- `simple_build_runner.exe` was not published in `tools-1.0.0-rc.76.1` (MIR
  borrow error in `lib.common.cache_host_authority_v1` on `core-c-bootstrap`
  MSVC); its 4 toolchain records are categorized under `toolchain.build_runner`.
