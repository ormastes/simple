# Simple release/1.0.0 — Plan 11 Wave 4: Tracking DB Categorization Delta

**Baseline:** `release/1.0.0` @ `ccd50ad2133` (synced 2026-12-16).
**Ledger:** [plan11_wave4_db_categorization_2026-12-16.sdn](plan11_wave4_db_categorization_2026-12-16.sdn)
**Wave 1:** [plan11_unresolved_db_categorization_2026-12-15.md](plan11_unresolved_db_categorization_2026-12-15.md)
**Wave 2:** [plan11_wave2_p2_p3_db_categorization_2026-12-15.md](plan11_wave2_p2_p3_db_categorization_2026-12-15.md)
**Wave 3:** [plan11_wave3_db_categorization_2026-12-16.md](plan11_wave3_db_categorization_2026-12-16.md)
**Parent plan:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

## Scope

After Wave 3 landed, parallel lanes filed five new native-build / Stage 2 HIR
bugs and one Option-argument guard bug, while three Wave 3 records had their
claims released. This wave classifies those **9 unresolved bug records** with
`unknown` applicability using the Plan 9 U0–U4 rubric.

At apply time, **5 records** were unclaimed and applied (`bug=5`). **4 records**
carried active claims and were preserved byte-identical via `--skip-claimed`
(the Option-arg guard bug plus the three re-claimed Wave 3 records).

## Method and results

1. Exported the live DBs with `simple tracking list --tracker=all --format=sdn`
   and cross-referenced active claims against the Wave 1–3 ledgers.
2. Ran **2 parallel domain lanes** (native-build/HIR worker performance and
   Option-argument typing), checking recent PRs (#17612, #17656, #17666, #17668,
   #17670) against the current source. All **9 rows** are `reviewed`.
3. Applied with `simple tracking classify --batch <ledger> --skip-claimed
   --by plan11-wave4-triage --date 2026-12-16`:
   - **Applicability:** 8 `configuration_specific`, 1 `environment_specific`.
   - **Work kind:** 4 `implementation`, 3 `verification`, 1 `performance`,
     1 `investigation`.
4. **Root-cause findings recorded in the ledger:**
   - `native_build_main_jit_demotion_keeps_coordinator_interpreted_2026-12-16`:
     seed HIR field-type inference (`hir/lower/expr/access.rs`) fails on the
     `ANY` trait-error receiver and `ResultTypeMapping.ok_c_type`, forcing JIT
     demotion to the interpreter.
   - `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16`: PR #17670's
     16-module serial window helps small closures, but larger single-worker
     closures still exceed the 6 GB cap (`toolchain.cli`).
   - `seed_presence_operator_call_arg_typed_as_class_2026-12-16`: PR #17670
     landed the call-site typed-local workaround; the root value-position `.?`
     lowering defect remains in the seed (`hir/lower/expr/control.rs`).
   - `stage2_hir_unresolved_reexport_chase_130s_per_module_2026-12-16`: failed
     re-export chases set `state.valid=false` in `module_reexport_materialization.spl`,
     bypassing the negative memo in `module_import_registration.spl` and
     re-walking per importer (~133–142 s/module).
   - `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`:
     commit `796d8f148e2` reclassifies V4 wall-budget retirement as a retryable
     `SLICE`; remaining work is the 24 GB single-worker fit and matrix re-run.
   - `option_arg_guard_sites_access_ui_2026-12-16` (claimed): PR #17668 patched
     the 22 symptom sites, but `check_optional_binding_argument` in the seed
     still ignores if-expression / `or` / `??` guards.

## SPipe verification

`test/03_system/app/tracking/feature/tracking_db_categorization_spec.spl` gained
its required `# @cover src/app/tracking/cli_mutate.spl 80%` header so it passes
the system-test coverage admission gate without `--no-cover-check`.

## Remaining cohort

- **179 records** remain unapplied solely due to active claims (164 from
  Waves 1–2 and 15 from Wave 3, including the 3 re-claimed records above).
- Across Waves 1–4, **1,182 records** have evidence-backed Plan 9 classifications
  in the canonical ledgers.

Categorization is **not closure**. No source fixes, hardware operations, or
acceptance closures were performed.
