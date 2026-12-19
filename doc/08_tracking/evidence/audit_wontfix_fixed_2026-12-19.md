# Audit Evidence: Wontfix & Fixed Bugs (2026-12-19)

- **Baseline:** `origin/release/1.0.0` at `26d2efb5a691805325b8759326124786de19f5c7`
- **Branch:** `work/audit-wontfix-fixed-20261219`
- **Host / Binary:** `linux-x86_64`, `/home/yoon/dev/simple/bin/simple` -> `bin/local/simple` (Rust bootstrap seed, build-commit `380c1296513a66266a61d2ea6f57e28aea4a4a12`, 2026-12-16; no pure-Simple `bin/release/x86_64-unknown-linux-gnu/simple` and no `src/compiler_rust/target/bootstrap/simple` present on this host).
- **Execution settings:** Sequential `--threads=2`, `timeout 180`, `SIMPLE_LIB=src`, host available RAM checked (`>= 25000 MiB`).

## 1. Wontfix Audit (106 total)

- **105 migrated split-repo bugs (`disposition=superseded`):**
  - `simple-os`: 81
  - `simple-caret-suite`: 19
  - `simple-browser`: 3
  - `simple-ide`: 2
  - Programmatic verification: 105/105 carry `disposition=superseded` and a valid `https://github.com/ormastes/simple-*` migration URL. Zero missing URLs or dispositions.
  - Borderline check: `cli_closure_required_field_init_omitted_2026-12-12` (P1, `apps.office`, `src/app/office/file_formats.spl`) notes fix in `#16252` and is validly migrated to `ormastes/simple-ide/pull/2`. All 8 non-`src/os/` `simple-caret-suite`/`simple-ide` paths are genuine caret/orchestrator/office items migrated to their respective split repos. None reopened.
- **1 non-migrated `wontfix`:**
  - `recoverable_unwind_backend_abi_missing_2026-08-25` (P3, `bugs_active`): **KEPT `wontfix`**. Simple does not support exceptions by design (`doc/07_guide/language/error_handling.md:9`); fail-closed cleanup landed in `work/unwind-failclosed-20261217`. Both cited specs verified PASS locally:
    - `test/01_unit/compiler/50.mir/mir_verify/mir_verify_no_exceptions_spec.spl`: `outcome=OK executed=1 passed=1 failed=0 skipped=0`
    - `test/01_unit/compiler/backend/recoverable_unwind_typed_dest_source_spec.spl`: `outcome=OK executed=3 passed=3 failed=0 skipped=0`

## 2. Fixed Bug Audit (24 total -> 0 remaining `fixed`)

### A. Transitioned to `closed` (17)

#### Freshly verified GREEN on this Linux x86_64 host + valid Tracking v2 §9 receipts (10)
| Bug ID | Sev | Table | Local Linux Run | Prior §9 Receipt SHA |
|---|---|---|---|---|
| `seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12` | P1 | `bugs_active` | `2/2` + `2/2` PASS | `41218f7ceb05` (ancestor) |
| `actor_facade_bare_export_loads_second_module_copy_2026-12-01` | P2 | `bugs_active` | `1/1` + `1/1` PASS | `41218f7ceb05` (ancestor) |
| `hir_register_imported_trait_restore_dangling_assoc_names_2026-12-17` | P2 | `bugs_active` | `3/3` + `4/4` PASS | `f7bbffe2a51c` (ancestor) |
| `imported_spawn_binds_language_builtin_in_run_2026-12-01` | P2 | `bugs_active` | `1/1` + `2/2` PASS | `41218f7ceb05` (ancestor) |
| `script_toplevel_initializers_eager_and_twice_2026-12-16` | P2 | `bugs_active` | `6/6` + `6/6` PASS | `f2f1384064a9` (ancestor) |
| `seed_defer_skipped_on_question_mark_2026-11-30` | P2 | `bugs_active` | `1/1` + `1/1` PASS | `16f1570a2343` (ancestor) |
| `seed_native_pinned_closure_capture_reader_cost_2026-12-13` | P2 | `bugs_active` | `4/4` + `1/1` PASS | PR `#18398` (`2dee2257172`, merged) |
| `light_test_daemon_lane_slower_than_direct_after_shell_spawn_fix_2026-09-13` | P3 | `bugs_active` | `3/3` (direct; 1 daemon-died) + `2/2` PASS | `ad2a771a2745` (ancestor) |
| `managed_cuda_selection_test_stale_llvm_index_config_2026_12_16` | P3 | `bugs_active` | `1/1` + `2/2` PASS | `3c8cebbf33b5` (ancestor) |
| `registry_client_status_bools_to_result_2026-12-16` | P3 | `bugs_active` | `3/3` + `6/6` PASS | `4e98b44edec7` (ancestor) |

#### Closed via valid prior §9 rebuilt-seed receipts (7; local seed is stale 2026-12-16 `380c1296513a`)
| Bug ID | Sev | Table | Valid §9 Receipt SHA | Local Stale-Seed Observation |
|---|---|---|---|---|
| `jit_if_expression_array_aliases_source_2026-12-01` | P1 | `bugs_active` | `41218f7ceb05` (ancestor, win rebuilt seed `2/2`+`2/2`, cargo `135/135`) | `2/2` + `1/2` (repro'd pre-fix `b=4:-2` on stale Dec 16 seed) |
| `seed_hir_result_identity_fatal_e1003_run_orchestrator_2026-12-19` | P1 | `bugs` | `3f2c6fbd5ae6` (ancestor, linux-aarch64 rebuilt seed `2/2`+`3/3`) | Skipped (`0/2`, `0/3`, `target/bootstrap/simple` absent) |
| `seed_option_guard_ignored_presence_proven_val_2026-12-19` | P1 | `bugs` | `3f2c6fbd5ae6` (ancestor, linux-aarch64 rebuilt seed `1/1`+`1/1`) | Skipped (`0/1`, `0/1`, `target/bootstrap/simple` absent) |
| `jit_f64_list_get_some_compare_false_2026-12-09` | P2 | `bugs_active` | `41218f7ceb05` (ancestor, win rebuilt seed `4/4`+`2/2`, cargo `6/6`) | Interp `2/2`+`1/1` PASS; JIT child failed `expect(err).to_equal("")` on seed warning banner |
| `seed_if_val_wildcard_matches_none_2026-12-19` | P2 | `bugs` | `3f2c6fbd5ae6` (ancestor, linux-aarch64 rebuilt seed `5/5`+`3/3`) | Timeout 180s (pre-fix `while val _ = None` loop on stale Dec 16 seed) |
| `seed_jit_raw_i64_eq_nil_compiles_as_eq_3_2026-12-19` | P2 | `bugs` | `3f2c6fbd5ae6` (ancestor, linux-aarch64 rebuilt seed `4/4`+`1/1`) | `4/4` + `0/1` (repro'd pre-fix `eq=true` on stale Dec 16 seed) |
| `seed_interp_enum_pattern_binds_foreign_variant_2026-12-17` | P3 | `bugs_active` | `41218f7ceb05` (ancestor, win+linux rebuilt seed `4/4`+`2/2`) | `3/4` (repro'd pre-fix `-1 != 3` on stale Dec 16 seed) + `2/2` |

### B. Transitioned to `verification_pending` (7)

| Bug ID | Sev | Table | Reason |
|---|---|---|---|
| `interp_flattened_initializer_aliased_fn_import_not_found_2026-12-18` | P1 | `bugs` (new shard) | Fix in PR `#18436` (`4b86c746f41`), no v2 receipts yet; stale Dec 16 seed errors `function sys_getpid not found` on both specs. Needs rebuilt seed verification. |
| `seed_export_use_group_voided_by_private_name_2026-12-19` | P1 | `bugs` (new shard) | Fix in PR `#18444` (`d51776f57c1`), no v2 receipts yet; local `1/1`+`14/14` only exercises `pub time_format` in `.spl`, not rebuilt `export_handler.rs`. |
| `native_module_name_collision_app_package_registry_auth_2026-12-16` | P2 | `bugs_active` | Local unit specs `2/2`+`4/4` PASS, but no v2 acceptance/receipts and doc explicitly leaves Stage-2 `--source src/app native-build` end-to-end verification pending. |
| `stage2_interp_field_receiver_push_aliases_2026-12-13` | P2 | `bugs_active` | PR `#17716` (`0a668e07e7e`) in HEAD; no v2 acceptance/receipts in shard; local seed `13/13`+`13/13` PASS, no Stage-2 binary on this host. |
| `stage2_interp_mut_param_push_aliases_caller_2026-12-13` | P2 | `bugs_active` | PR `#17716` (`0a668e07e7e`) in HEAD; no v2 acceptance/receipts in shard; local seed `13/13`+`9/9` PASS, no Stage-2 binary on this host. |
| `stage2_interp_mut_param_rebind_push_mutates_source_2026-12-13` | P2 | `bugs_active` | PR `#17716` (`0a668e07e7e`) in HEAD; no v2 acceptance/receipts in shard; local seed `5/10` (seed-known diffs) + `13/13` PASS, no Stage-2 binary on this host. |
| `stage2_interp_push_aliases_shared_array_2026-12-13` | P2 | `bugs_active` | PR `#17716` (`0a668e07e7e`) in HEAD; no v2 acceptance/receipts in shard; `bug_fix_claims` `waiting_verify` for Stage 2/3/4; local seed `13/13`+`8/8` PASS, no Stage-2 binary on this host. |
