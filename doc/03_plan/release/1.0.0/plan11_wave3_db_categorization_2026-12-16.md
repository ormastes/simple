# Simple release/1.0.0 — Plan 11 Wave 3: Tracking DB Categorization Delta

**Baseline:** `release/1.0.0` @ `56fa03ea1f8` (synced 2026-12-16).
**Ledger:** [plan11_wave3_db_categorization_2026-12-16.sdn](plan11_wave3_db_categorization_2026-12-16.sdn)
**Wave 1:** [plan11_unresolved_db_categorization_2026-12-15.md](plan11_unresolved_db_categorization_2026-12-15.md)
**Wave 2:** [plan11_wave2_p2_p3_db_categorization_2026-12-15.md](plan11_wave2_p2_p3_db_categorization_2026-12-15.md)
**Parent plan:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

## Scope

Waves 1 and 2 categorized 1,132 unresolved records. After Wave 2 landed, parallel
lanes filed additional bugs and TODOs, and three Wave 1 bugs had their active
claims released. This wave applies the Plan 9 U0–U4 rubric to all **41**
remaining newly filed or newly unclaimed unresolved records with `unknown`
applicability on `release/1.0.0`: **38 bugs**, **2 TODOs** (`1478`, `417`), and
**1 feature** (`FR-DRIVER-0008`).

At apply time, **26 records** were unclaimed and applied immediately (`bug=23`,
`todo=2`, `feature=1`). **15 records** carried active claims (`fixing` or
`waiting_verify`) and were preserved byte-identical via `--skip-claimed`; their
proposed classifications remain in the ledger for their claim owners.

## Method

1. Exported the live merged Bug DB, TODO DB, and Feature DB with
   `simple tracking list --tracker=all --format=sdn` and cross-referenced
   `bug_fix_claims` and `todo_work_claims` against the Wave 1 and Wave 2 ledgers.
2. Partitioned the 41 records into **3 disjoint parallel domain lanes**:
   - Lane 1 (13): compiler frontend, HIR, types, seed interpreter/JIT, and driver framework feature.
   - Lane 2 (15): MIR/backend, struct/array copy aliasing, seed native-build admission, and runtime/core-lib crypto and text.
   - Lane 3 (13): test runner lifecycle/memory admission, package registry and loader, Caret packaging, and execution/Vulkan qualification.
3. Each lane verified the owning source file and referenced regression specs on
   disk, assigned applicability, component, work kind, confidence, selectors, and
   rationale, and checked exact ID coverage. All 41 rows are `reviewed`.
4. Applied with `simple tracking classify --batch <ledger> --skip-claimed
   --by plan11-wave3-triage --date 2026-12-16` after a clean `--dry-run`
   (26 validated, 15 skipped).

## Results

- **41 records** classified in the ledger (41 `reviewed`, 0 `unknown` components):
  - **Applicability:** 7 `common`, 26 `configuration_specific`,
    6 `platform_specific`, 1 `multi_platform`, 1 `environment_specific`.
  - **Work kind:** 27 `verification`, 11 `implementation`,
    2 `investigation`, 1 `release_qualification`.
- **26 records applied** (`bug=23`, `todo=2`, `feature=1`); **15 held
  untouched** because they carry active claims.
- **Non-obvious root-owner corrections:**
  - Seed interpreter and JIT module-init bugs were separated from the pure-Simple backend (`interpreter.eval` and `toolchain.bootstrap_seed`).
  - `fresh_seed_prepare_text_copies_atlas_2026-12-15` was traced from the `font_renderer.spl` symptom to the seed stored-array copy planner (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`).
  - `stage2_hir_lower_worker_dies_exit_minus1_no_diagnostic_2026-12-16` was scoped to dead-worker exit attribution (`driver_ice_boundary.spl`) rather than the last HIR warning line.
  - `FR-DRIVER-0008` (seed bitfield HIR/MIR/sema codegen) was marked `verification` against the landed seed implementation in `type_registration.rs`.
  - `test_runner_fanout_no_host_memory_admission_windows_2026-12-15` was kept as `implementation` because the Windows reserve default and cross-process bootstrap admission remain unimplemented.

## Remaining cohort

- The **15** Wave 3 claimed records and the **164** Wave 1/Wave 2 claimed records
  (179 total) remain unapplied solely due to active claims; their claim owners
  can apply the ledger rows on release.
- Across Waves 1–3, **1,173 records** have evidence-backed Plan 9 classifications.

Categorization is **not closure**. No source fixes, hardware operations, or
acceptance closures were performed; receiving leads must still run the original
acceptance on an admitted artifact for their environment.
