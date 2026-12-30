# Full Multi-Job Strict `file -> obj` Bootstrap & Parallel Bug/TODO Fix Plan (`release/1.0.0`)

**Date:** 2026-12-26
**Planners:** Gemini Neon (High) + Gemini Carbon (High)
**Target Branch:** `release/1.0.0`
**Host:** `spark-f0ce` (`linux-aarch64`, 20 ARM64 cores, 121 GiB RAM, LLVM 23.1.0, `rustc 1.99.1` / `nightly-2026-09-15`)
**Build Mode:** Strictly **`file -> obj`** (`--compile-mode=file` / `--build-mode=file`, `SIMPLE_FILE_WORKERS=1`; never HIR/MIR phased or shard builds).

---

## 1. Strict `file -> obj` Execution Rule

Every bootstrap phase and verification command executes under a sanitized environment with phased/shard overrides explicitly stripped:

```sh
env -u SIMPLE_ALLOW_PHASED_DEBUG_BUILD -u SIMPLE_FILE_WORKERS \
    -u SIMPLE_HIR_SHARDING -u SIMPLE_MIR_SHARDING \
    SIMPLE_FILE_WORKERS=1 ...
```

- Always pass `--compile-mode=file` / `--build-mode=file` explicitly (guards against `stage3-native-host-link-policy.shs` defaulting to `shard` when omitted).
- Never pass `--build-mode=phased`, `--compile-mode=shard`, `--parse-sharding`, `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, or `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.
- Pass `--jobs=8 --max-rss-kib=46137344 --rss-cap-mode=enforce` + `BOOTSTRAP_VERIFY_BUILD_THREADS=4` to `phase2.shs` (overrides its 7.44 GiB default clamp that serializes verify builds), and omit `--produce-receipt=` so Phase 2 stops cleanly before legacy serial `--resume-stage3-from-admitted`.

---

## 2. Parallel Disjoint Fix Lanes (`L1`–`L10` + Sequenced Wave 2)

Workers never touch `doc/08_tracking/**`, `config/build/carbon_lib_packs.sdn`, `*.xxh3_*.csm`, protected bootstrap scripts, or frozen migrated sources (`config/check/frozen_migrated_sources.sdn`). Single integrator **L0** handles merges, Carbon pack checks, tracking DB updates, `.xxh3_*.csm` resealing, local gate tiers, and Carbon exact-head PR reviews.

### Wave 1 Core (`L1`–`L6`)
- **L1 (`src/compiler_rust/**`):** 7 seed fixes (`optional_bool_condition_is_presence_when_compiled_2026-12-23`, `entry_file_reexported_name_not_visible_to_own_calls_2026-12-24`, `imported_function_loses_to_seed_name_list_2026-12-25`, `seed_built_simple_core_rt_exit_calls_itself_2026-12-25`, `seed_native_module_initializers_run_twice_2026-12-25`, `seed_native_imported_untyped_val_read_as_any_2026-12-25`, `seed_coalesce_local_optional_type_context_2026-12-23`).
- **L2 (`src/compiler/80.driver/**`):** `native_file_worker_refuses_mcdc_streaming_2026-12-24`, `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12`.
- **L3 (`src/compiler/{10.frontend,20.hir,30.types}/**`):** `native_object_key_holds_scv_snapshot_path_2026-12-24` specs + `duplicate_top_level_function_lane_divergence_2026-12-22` body-preservation fix.
- **L4 (`src/compiler/{50.mir,70.backend}/**`):** `mir_lowering_hir_codec_generated_file_over_10gb_2026-12-24` per-function release + 16-function mid-emit flush, `mcp_native_source_form_gaps_2026_10_11` named `Result.map`/`map_err` mappers, `release_stage2_per_call_rss_slope_2026-12-14` hoisting.
- **L5 (`src/app/cli/**`, `src/runtime/**`, `src/lib/nogc_sync_mut/sffi/**`):** `full_cli_unresolved_rt_cli_and_hosted_runtime_symbols_2026-11-30` core-C & SFFI cleanup, `native_u8_array_oob_read_returns_zero_2026-12-23` C helper (`rt_array_u8_index_checked`).
- **L6 (`scripts/bootstrap/tests/**`, `test/05_perf/compiler/hir/**`, `bootstrap_intensive_spec.spl`):** `hir_rss_slope_budget.shs` 20-mod batch scoring, `rss_static_ceiling_52gib_request_2026-11-14`, `bootstrap_intensive_spec.spl` 36/36 real assertions, `cranelift-codegen-scope-rss-test.shs` `--runtime-bundle`.

### Parallel TODO & `file -> obj` Lanes (`L7`–`L10`)
- **L7 (`src/app/io/_CliCompile/**`, `src/app/compiler_entrypoint/**`, `csm_seal.spl`):** `todo:1271`, `bug:scv_object_index_unsealed_accepted_after_seal_delete_2026-12-19`, `bug:scv_fallback_spec_premise_stale_after_auto_cold_init_2026-12-19`.
- **L8 (`src/app/test_runner/**`, `src/app/test_runner_new/**`, `src/lib/nogc_sync_mut/test_runner/**`):** `todo:1522`, `bug:system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04`, `todo:1255`, `todo:1294`.
- **L9 (`src/app/mcp/**`, `src/app/simple_lsp_mcp/**`, `src/lib/nogc_sync_mut/lsp/**`):** `bug:lsp_mcp_server_process_leak_2026-07-05`, `bug:lsp_code_action_edit_emit_parse_mismatch_2026-06-16`, `bug:app_mcp_intensive_spec_is_84s_not_a_hang_eight_real_failures_2026-08-10`, `todo:720`/`todo:790` prep.
- **L10 (`cranelift-codegen-scope-rss-test.shs`, `bootstrap_phase_command_owner_test.shs`, `test/01_unit/compiler/codegen/**`, `primitive_to_i64_collision.spl`):** migrate `cranelift-codegen-scope-rss-test.shs:81` from `SIMPLE_FILE_WORKERS=0` to `SIMPLE_FILE_WORKERS=1`, `todo:752`, `todo:1586`, harness prep for `todo:751`/`1585`/`1588`.

### Sequenced Wave 2 (After Wave 1 Merges, Concurrent with Phase 2)
- **L2-W2 (`src/compiler/80.driver/**`):** `todo:1143` (`file -> obj` full-closure orphan claim replay), `todo:1414`, `todo:731`, `todo:1257`, `todo:509`/`todo:885`.
- **L4-W2 (`src/compiler/50.mir/**`, `70.backend/**`):** wire `[u8]` MIR index to `rt_array_u8_index_checked`, local/loop array+dict reclaim (`native_dropped_array_never_freed_rc78_2026-12-23`, `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14`, `credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08`), `native_trait_method_on_struct_field_crashes_compiler_2026-12-24`, `todo:1584`/`1585`/`1587`/`1588`/`1269`.

---

## 3. Per-Phase Bug & TODO Closure Checklist (Tracking v2 §9)

- **Phase 1 (Seed):** 12 bugs + 5 TODOs (`todo:1468`, `1484`, `1221`, `1521`, `1501`).
- **Phase 2 (Stage 2 `file -> obj`):** 27 bugs (incl. P0 `seed_llvm_imported_return_type_lost_2026-12-25` & P0 VP `mir_ledger_inventory_refused_selected_overlay_row_2026-12-24`) + 23 TODOs (`todo:1534`, `1536`, `1522`, `1532`, `1535`, `881`, `1129`, `1216`, `1257`, `1259`, `1272`, `1352`, `1373`, `1404`, `1561`, `1229`, `1232`, `1233`, `1584`–`1588`).
- **Phase 3 (`P3a -> P3b` `file -> obj`):** 21 bugs (incl. P0 VPs `stage3_bootstrap_closure_mir_lowering_retention_2026_10_20` & `stage3_hir_contract_model_partial_integration_2026_08_14`) + 11 TODOs (`todo:880`, `731`, `1231`, `1269`, `1271`, `1294`, `1296`, `1374`, `1375`, `1504`, `1411`).
- **Phase 4a/4b + Phase 5/6 (`file -> obj`):** 13 bugs + 26 TODOs (`todo:1143`, `508`, `509`, `882`, `885`, `887`, `1223`, `1227`, `1228`, `1230`, `1251`, `1390`, `1255`, `751`, `752`, `789`, `883`, `1514`, `1530`, `720`, `790`, `1106`, `1320`, `1302`, `65`, `66`, `1414`, plus `1409` if passing).
- **Keep `verification_pending`:** Off-host Windows/macOS/FreeBSD, `multi_platform` (`todo:725`, `bootstrap_portability_stale_owner_contracts_2026_10_12`, etc.), `todo:319`, `todo:320`, `todo:961`, `physical-board-native`, frozen-file blocked (`duplicate_top_level_function_lane_divergence_2026-12-22`), CI/release-asset rows, and legacy MSVC Stage-2 rows with exact `resume_condition`.
- **Keep `open`:** Policy holds (`text_index_char_compiler_codegen_switch_held_2026-11-03`, `char_literal_lexer_switch_staged_2026-11-03`, `stage4_resume_from_admitted_gap_2026-08-14`, `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09`, `enum_bare_name_collision_registry_2026-08-01`, `selfhost_folder_neighbour_private_helper_bound_without_import_2026-12-24`), Lean proofs (`ownership_flow_transfer_refinement_verification_2026-11-07`), published-release gates (`sdk_downloads_...`, `rc74_spk_...`), `src/os/**` QEMU (`sosix_qemu_...`), C-to-Simple core migration (`stage4_full_cli_pure_runtime_provider_authority_missing_2026-12-14`, `todo:1445`), legacy script retirement (`todo:747`), ADR-005 staged flips (`todo:339`, etc.), and Phase-7 internal linker (`todo:804`).
