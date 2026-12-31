# Lane 21: Fixed-Status Pure-Simple Bug Verification & Closure Sweep (`release/1.0.0`)

- **Date:** 2026-12-31
- **Lane:** `rel100-lane21` (`work/rel100-lane21-fixed-bug-closures`)
- **Base `origin/release/1.0.0` SHA:** `b7477470ff44741f8039d1c6695f35762ef8e76d`
- **v22 Flat-Pool Prevention Spec Fix SHA:** `f35a959abd30501260e13a15749c6881638ca14a`
- **Host Environment:** `linux_x86_64`
- **Bootstrap Seed Binary:** `sha256=487bdd6dd9392706f977a5a2bd1769ca20caa6fead3d7a77254dab5149279c26`
- **Admitted Pure-Simple Stage-2 LLVM Binary:** `source_sha=698005a0623bef9a209d03f3b93d069602235216`, `sha256=274129e19d94d1c5cb58a7800006ab23d4d95cfd9559837372dace212213da5c`
- **Scope:** All 13 non-seed `fixed` bugs on `origin/release/1.0.0` (the 5 `seed_*` bugs skipped per Rust seed fade-out rule).

## Summary

- **Closed (`fixed -> closed`):** 13 / 13
- **Transitioned to `verification_pending`:** 0 / 13
- **Spec regression caught & repaired during verification:** `test/01_unit/compiler/frontend/flat_pool_index_bounds_prevention_spec.spl` failed 8/9 on `b7477470ff` because commit `747c6256cf` bumped flat-pool codec v21 -> v22 by inserting `array_generic_sizes` at index 1 of `flat_type_pools_dump`, shifting 4 hardcoded `type_base` offsets (`5->6`, `14->15`, `31->32`, `42->43`). Repaired in commit `f35a959abd` and re-verified 9/9 PASS.
- **Tracking v2 backfill:** Backfilled complete Tracking v2 §9 & §10 tables (`bug_classification`, `bug_effort`, `bug_acceptance`, `bug_acceptance_receipts`, `bug_disposition`, `bug_closure`) on `kept_sheet_class_variables_reread_each_page_2026-12-30.sdn`.

## Per-Bug Verification Matrix

| # | Bug ID | Sev | Transition | Fix Ancestry (HEAD / S2) | Live Verification Evidence (`linux_x86_64`) |
|---|---|---|---|---|---|
| 1 | `dir_list_reads_uninitialized_names_when_folder_shrinks_2026-12-30` | P1 | `fixed -> closed` | `6b1e5f2df3` (YES / YES) | C selfcheck `src/runtime/test/rt_dir_list_shrink_selfcheck.c` PASS (exit 0); `rt_dir_list_shrink_repro_spec.spl` 1/1 PASS; `rt_dir_list_shrink_prevention_spec.spl` 2/2 PASS |
| 2 | `kept_sheet_class_variables_reread_each_page_2026-12-30` | P2 | `fixed -> closed` | `90830aa41c`, `75e13600ed` (YES / YES) | `kept_sheet_isolation_spec.spl` 15/15 PASS; `css_extract_cache_key_spec.spl` 3/3 PASS |
| 3 | `native_web_renderer_opacity_group_one_row_2026_12_24` | P2 | `fixed -> closed` | `38d1c84dee` (YES / YES) | `css_opacity_group_rows_spec.spl` 4/4 PASS; `css_opacity_group_rows_prevention_spec.spl` 3/3 PASS; Stage-2 LLVM probe (`css_opacity_group_composite_into`, `y=280`, offset `84007 > 65535`, `alpha=158`) `changed=12 OPACITY_NATIVE_PASS` (exit 0) |
| 4 | `ui_build_dyn_page_part_smf_never_below_4096_bytes_2026-12-30` | P2 | `fixed -> closed` | `97c9de006b` (YES / YES) | `ui_build_cli_spec.spl` 6/6 PASS; `ui_build_simple_binary_and_dyn_limit_prevention_spec.spl` 2/2 PASS |
| 5 | `damaged_flat_pool_index_crashes_rebuild_2026-12-31` | P3 | `fixed -> closed` | `bf9b578a99` + `f35a959abd` (YES / YES) | `damaged_flat_pool_index_repro_spec.spl` 2/2 PASS; `flat_pool_index_bounds_prevention_spec.spl` 9/9 PASS (after v22 offset repair in `f35a959abd`) |
| 6 | `editor_controller_spec_md_buffer_content_two_globs_2026-12-24` | P3 | `fixed -> closed` | HEAD (YES / YES) | `editor_controller_spec.spl` 94/94 PASS; `editor_spec_fixture_hygiene_prevention_spec.spl` 3/3 PASS |
| 7 | `editor_gui_spec_quick_switch_matches_test_directory_2026-12-24` | P3 | `fixed -> closed` | HEAD (YES / YES) | `editor_gui_spec.spl` 80/80 PASS; `editor_spec_fixture_hygiene_prevention_spec.spl` 3/3 PASS |
| 8 | `editor_gui_spec_reads_moved_definitions_in_old_files_2026-12-24` | P3 | `fixed -> closed` | HEAD (YES / YES) | `editor_gui_spec.spl` 80/80 PASS; `editor_spec_fixture_hygiene_prevention_spec.spl` 3/3 PASS |
| 9 | `file_worker_incremental_dirs_never_removed_2026-12-30` | P3 | `fixed -> closed` | `6af7a40dd7` (YES / YES) | `native_file_worker_inc_stale_dir_repro_spec.spl` 3/3 PASS; `native_file_worker_inc_stale_dir_prevention_spec.spl` 9/9 PASS; `native_file_worker_incremental_io_v1_spec.spl` 25/25 PASS |
| 10 | `hir_cache_large_entry_example_needs_4gb_on_seed_2026-12-23` | P3 | `fixed -> closed` | `ac6fcb187f` (YES / YES) | `hir_cache_entry_integrity_spec.spl` 13/13 PASS (Max RSS 2,677,548 KB = 2.55 GiB < 4 GB, 31.60 s); `hir_cache_large_entry_streaming_spec.spl` 6/6 PASS; `hir_cache_envelope_reader_spec.spl` 13/13 PASS |
| 11 | `interpreter_file_read_result_directory_is_empty_text_2026-12-30` | P3 | `fixed -> closed` | `adeee943b0` (YES / YES) | `file_read_result_directory_repro_spec.spl` 3/3 PASS; `file_read_result_directory_prevention_spec.spl` 3/3 PASS; Stage-2 LLVM probe (`file_read_result("/tmp")`) `DIR_READ_NATIVE_PASS err=cannot open directory: /tmp` (exit 0); prior `darwin-arm64` `seed_jit` PASS receipts retained |
| 12 | `jit_interpreter_spec_any_signature_example_fails_2026-12-22` | P3 | `fixed -> closed` | `041b3de96a` (YES / YES) | `jit_interpreter_spec.spl` 5/5 PASS; `jit_interpreter_any_warning_prevention_spec.spl` 2/2 PASS |
| 13 | `native_build_receipt_specs_red_on_stale_source_text_2026-12-25` | P3 | `fixed -> closed` | HEAD (YES / YES) | `native_build_warm_receipt_spec.spl` 11/11 PASS; `native_build_direct_warm_route_spec.spl` 3/3 PASS |
