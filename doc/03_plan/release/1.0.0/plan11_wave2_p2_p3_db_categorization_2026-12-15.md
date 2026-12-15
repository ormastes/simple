# Simple release/1.0.0 — Plan 11 Wave 2: P2/P3 Tracking DB Categorization

**Baseline:** `release/1.0.0` @ `bf3aa2cbfce` (synced 2026-12-15).
**Ledger:** [plan11_wave2_p2_p3_db_categorization_2026-12-15.sdn](plan11_wave2_p2_p3_db_categorization_2026-12-15.sdn)
**Wave 1:** [plan11_unresolved_db_categorization_2026-12-15.md](plan11_unresolved_db_categorization_2026-12-15.md)
**Parent plan:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

## Scope

Wave 1 categorized the 340 unresolved P0/P1 records. This wave applies the same
Plan 9 U0–U4 rubric to the **792 unresolved P2/P3 records** with unknown
applicability on `release/1.0.0`: **356 bugs**, **391 TODOs** (210 P2, 181 P3),
and **45 features** (all P2). Closed historical records remain untouched.

Of the 104 unresolved P0/P1 records still showing `unknown` applicability at the
initial lane snapshot, 99 were Wave 1 records held untouched under active claims
in the Bug DB, and 5 were newly filed after Wave 1 landed.

## Method

1. Exported the live merged Bug DB, TODO DB, and Feature DB with
   `simple tracking list --tracker=all --format=sdn`.
2. Partitioned 787 records into **15 disjoint parallel domain lanes** (compiler
   backend, compiler frontend, runtime & core lib, SimpleOS/platform/GUI,
   toolchain/testing, developer tools/apps, and features), each capped at 58
   records so every lane could verify evidence on disk rather than rely on
   migrated candidate labels. Five P2/P3 `verification_pending` bugs filed while
   the lanes ran (PRs #17535, #17554, and #17557) were classified in a rebase delta lane,
   while `todo 510` was already classified upstream.
3. Each lane verified `root_owner_ref` on disk, assigned applicability,
   component, work kind, confidence, selectors, and rationale, and self-checked
   exact ID coverage. Selector values were normalized to the canonical taxonomy
   (`web`, `simpleos`, `x86_32`).
4. Rebased onto `bf3aa2cbfce` without overwriting concurrent bug-shard updates,
   then applied with `simple tracking classify --batch <ledger> --skip-claimed
   --by plan11-wave2-triage --date 2026-12-15`. Both dry-run and apply validated
   all rows up front through `tracking_policy_classify` and
   `tracking_policy_validate_scope`.

## Results

- **791 records** classified in the ledger (**789 `reviewed`, 2 `candidate`**,
  0 `unknown` components):
  - **Applicability:** 223 `common`, 388 `configuration_specific`,
    92 `platform_specific`, 23 `multi_platform`, 65 `environment_specific`,
    1 `not_applicable`.
  - **Work kind:** 466 `verification`, 189 `implementation`,
    54 `performance`, 21 `investigation`, 14 `test_development`, 11 `mixed`,
    10 `migration`, 9 `design`, 7 `release_qualification`, 3 `maintenance`,
    3 `refactor`, 3 `integration`, 1 `research`, 1 `triage`.
- **671 records applied** (`bug=250`, `todo=376`, `feature=45`); **121 held
  untouched** because they carry active claims in the Bug DB (their proposed
  classifications remain in the ledger for their claim owners).
- Several migrated candidate components were corrected to their true root
  owners (for example `simpleos.nvfs` / `compiler.sffi` placeholder labels,
  seed Cranelift JIT defects under `jit.cranelift`, and `provider_loader_*`
  defects under `loader`).

## Remaining cohort after Wave 2

- **121** Wave 2 records and **99** Wave 1 records remain unapplied solely due
  to active claims; their claim owners can apply the ledger rows on release.
- **5** newly filed P0/P1 bugs and **1** P4 TODO remain unclassified.

Categorization is **not closure**. No source fixes, hardware operations, or
acceptance closures were performed; receiving leads must still run the original
acceptance on an admitted artifact for their environment.
