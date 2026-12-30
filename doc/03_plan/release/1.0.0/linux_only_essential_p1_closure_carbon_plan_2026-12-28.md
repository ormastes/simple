# Linux-Only Essential P1 Closure Carbon Plan (`release/1.0.0`, 2026-12-28)

- **Baseline SHA:** `edfb855b2ad0e5f6949dd0ea2bbe78435d093e0a` (`origin/release/1.0.0`, tag `v1.0.1`)
- **Host:** `linux_aarch64` (`spark-f0ce`, 122 GiB RAM, 174 GiB disk free, LLVM 23 / `clang-18`, `qemu-system-{x86_64,aarch64,riscv64}`, EDK2/OVMF)
- **Date:** `2026-12-28`
- **Total Non-`closed` P0/P1 Bugs Audited:** **55** (`0` `open`, **16** `P1|fixed`, **27** Linux-closable `vp`/`blocked`, **12** off-host / hardware-blocked)
- **Companion Plan:** [essential_table1_table2_closure_and_host_remains_carbon_plan_2026-12-27.md](essential_table1_table2_closure_and_host_remains_carbon_plan_2026-12-27.md)

---

## 1. Execution Architecture (`Gemini Carbon (High)` Parallel Waves)

| Wave | Lane | Branch | Worktree | Owned Scope |
|---|---|---|---|---|
| Wave 1 | `L-SEED` | `work/rel100-lp1-seed-unwrap-20261228` | `/home/yoon/dev/wt-lp1-seed` | `src/compiler_rust/**` (fix `seed_unwrap_of_array_accessor`, build release seed `/home/yoon/.cache/carbon-lp1-bin/simple-seed`, verify `fat32_disk_failure_spec.spl`) |
| Wave 1 | `L-MIR-FIX` | `work/rel100-lp1-mir-residuals-20261228` | `/home/yoon/dev/wt-lp1-mir` | `src/compiler/50.mir/**` (3 MIR code-residual P1s) |
| Wave 1 | `L-FRONTEND-FIX` | `work/rel100-lp1-frontend-prep-20261228` | `/home/yoon/dev/wt-lp1-frontend` | `src/compiler/10.frontend/desugar/placeholder_lambda.spl` + `SIMPLE_TEXT_INDEX_CHAR=1` non-MIR audit |
| Wave 1 | `L-FIX16` | `work/rel100-lp1-close-16-fixed-20261228` | `/home/yoon/dev/wt-lp1-fix16` | `doc/08_tracking/bug/db/*.sdn` (audit & promote 16 `P1|fixed` -> `closed`, `DUP_COUNT=0`) |
| Phase 2 | `L-BOOT-S2` | `work/rel100-lp1-boot-s2-20261228` | `/home/yoon/dev/wt-lp1-boot-s2` | Canonical admitted Stage-2 build + `admit-built-stage2-compiler-tests.shs` (`SIMPLE_PHASE_RSS=1`) -> `/home/yoon/.cache/carbon-lp1-bin/stage2/` |
| Wave 2 | `L-S2-RSS` / `L-S2-FUNC1` / `L-S2-FUNC2` | per-lane | per-lane | 19 Stage-2 RSS/matrix + functional P1s sharing `/home/yoon/.cache/carbon-lp1-bin/stage2/` |
| Phase 3 | `L-S3-SELFHOST` | `work/rel100-lp1-s3-selfhost-20261228` | `/home/yoon/dev/wt-lp1-s3` | Stage-3 self-host rebuild & final 6 Stage-3 P1s |

### Single-Writer Merge & `.csm` Hygiene Protocol
1. Lanes never edit `/home/yoon/dev/simple`, `config/build/carbon_lib_packs.sdn`, `config/build/*.csm`, or release tags.
2. Coordinator serially rebases each lane onto `origin/release/1.0.0`, runs `build-carbon-libs.shs --check-versions --base origin/release/1.0.0` (bumping/resealing only if needed), verifies `DUP_COUNT=0`, `check-sdn-crc32-sealed`, `check-bug-close-evidence`, `direct-env-runtime-guard`, and `run-gate-tier.shs --tier local`, posts exact-head review, merges with `--admin --merge --match-head-commit <sha> < /dev/null`, deletes remote branch, cancels queued `Required Gates`, and removes worktree via `git worktree remove --force`.
3. Halt heavy builds immediately if free disk `< 70 GB` or available RAM `< 30 GB`.

---

## 2. Table A — 16 `P1|fixed` Bugs to Promote to `status=closed` (`L-FIX16`)

| # | Bug ID | Applicability | Component | Conf | Acc/Rcpt | Title |
|---:|---|---|---|---|---|---|
| 1 | `aes_gcm_misreads_byte_arrays_of_the_c_runtime_2026-12-24` | `configuration_specific` | `runtime` | `reviewed` | 1/1 | AES entry points of the Rust runtime encrypt with a wrong key, nonce and plaintext when the C runtime owns the byte arrays, without an error |
| 2 | `aspect_registration_changes_only_a_copy_2026-12-26` | `common` | `core_lib.aop` | `reviewed` | 3/3 | register_aspect and register_around_advice change only a copy of the registry |
| 3 | `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` | `configuration_specific` | `compiler.mir` | `reviewed` | 2/3 | A bound [u8] is unpacked on freestanding and wasm targets |
| 4 | `compiled_for_loop_sees_write_through_second_holder_2026-12-26` | `configuration_specific` | `toolchain.bootstrap_seed` | `reviewed` | 2/2 | Seed: a for loop sees a write that goes through another holder of the same instance |
| 5 | `native_absent_small_optional_reads_3_2026-12-24` | `?` | `?` | `?` | 0/0 | bug: natively an absent small optional reads as 3 in if val |
| 6 | `native_declared_list_of_u64_prints_address_2026-12-24` | `common` | `compiler.mir` | `reviewed` | 2/2 | Native: a declared list with u64 numbers gives addresses |
| 7 | `native_join_on_non_text_elements_prints_only_separators_2026-12-24` | `common` | `compiler.mir` | `reviewed` | 3/3 | Native: join on elements that are not text gives only the separators |
| 8 | `native_newtype_value_is_record_or_word_2026-12-24` | `common` | `compiler.mir` | `reviewed` | 3/3 | Native cast of a newtype or unit value to its number gives an address |
| 9 | `native_optional_list_copy_unequal_inside_containers_2026-12-23` | `common` | `compiler.mir` | `reviewed` | 2/2 | Native: a copied [T?] list inside a list, struct or enum value fails == |
| 10 | `native_spec_helper_lowers_without_release_passes_2026-12-26` | `common` | `testing.sspec` | `reviewed` | 2/2 | The native spec helper lowers without the release passes that every AOT build uses |
| 11 | `native_tuple_optional_member_from_branch_is_address_2026-12-25` | `common` | `compiler.mir` | `reviewed` | 2/3 | Native: an optional tuple member that comes from an if expression prints an address |
| 12 | `native_undeclared_return_tuple_shifted_2026-12-24` | `common` | `compiler.hir` | `reviewed` | 2/2 | A tuple returned by an imported function without a declared return type is read as a number |
| 13 | `native_untyped_param_cast_of_unit_gives_address_2026-12-25` | `common` | `compiler.mir` | `reviewed` | 2/2 | Native cast of a unit in a parameter without a type gives an address |
| 14 | `seed_jit_empty_u8_array_pop_returns_nil_word_2026-12-23` | `configuration_specific` | `compiler.seed` | `reviewed` | 2/4 | Seed JIT: pop, first or last on an empty array gives a silent value |
| 15 | `seed_module_variable_assignment_undone_by_next_change_2026-12-26` | `common` | `compiler.seed` | `reviewed` | 2/2 | Seed interpreter: an assigned module variable falls back to its old value at the next push or += |
| 16 | `tls12_handshake_messages_not_in_rfc_form_2026-12-25` | `common` | `core_lib.io` | `reviewed` | 2/2 | The TLS 1.2 server handshake does not take and send its messages as RFC 5246 has them |

## 3. Table B — 27 Linux-Closable `P1|verification_pending` & `P1|blocked` Bugs

| # | Status | Bug ID | Applicability | Component | Lane | Blocker(s) |
|---:|---|---|---|---|---|---|
| 1 | `verification_pending` | `build11_stage3_compile_context_corruption_2026-08-14` | `multi_platform` | `compiler.driver` | Phase 3 `L-S3-SELFHOST` | `qmp_w3_stage4` (stage4_or_target_img) |
| 2 | `blocked` | `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` | `common` | `compiler.mir` | Phase 2 `L-S2-RSS` | `blk_stage2_rc3_cs_remeasure` (verification_dependency) |
| 3 | `verification_pending` | `check_exits_2_without_message_under_selfhosted_run_2026-12-24` | `common` | `compiler.driver` | Phase 2 `L-S2-FUNC1` | `blk_selfhosted_spec_run` (verification) |
| 4 | `verification_pending` | `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17` | `configuration_specific` | `compiler.frontend` | Phase 2 `L-S2-RSS` | `blk_vpl4_spab_worker_rss` (verification) |
| 5 | `verification_pending` | `declared_return_type_not_enforced_2026-08-09` | `common` | `compiler.types` | Phase 2 `L-S2-FUNC1` | `blk_w3_return_census_and_app` (verification_pending) |
| 6 | `verification_pending` | `mcp_native_source_form_gaps_2026_10_11` | `configuration_specific` | `compiler` | Phase 2 `L-S2-FUNC1` | `blk_r2c_map_named_fn` (stage_dependency) |
| 7 | `verification_pending` | `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20` | `configuration_specific` | `compiler.mir` | Phase 2 `L-S2-RSS` | `blk_vpl4_cli_build_worker_rss` (verification) |
| 8 | `verification_pending` | `native_generic_integer_equality_false_2026-12-23` | `configuration_specific` | `compiler.mir` | Phase 1 `L-MIR-FIX` / Phase 2 `L-S2-FUNC2` | `blk_c2_open` (code_residual) |
| 9 | `verification_pending` | `per_file_worker_rss_runaway_stage2_producer_2026-12-17` | `configuration_specific` | `compiler.driver` | Phase 2 `L-S2-RSS` | `blk_vpl4_producer_worker_rss` (verification) |
| 10 | `verification_pending` | `phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12` | `common` | `compiler.driver` | Phase 2 `L-S2-FUNC1` | `blk_stage2_cold_matrix_rerun` (stage_dependency) |
| 11 | `verification_pending` | `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20` | `common` | `compiler.frontend` | Phase 1 `L-FRONTEND-FIX` / Phase 3 `L-S3-SELFHOST` | `blk_p1c_ph_untyped_native_20261217` (compiler) |
| 12 | `verification_pending` | `seed_coalesce_local_optional_type_context_2026-12-23` | `common` | `compiler.seed` | Phase 1 `L-SEED` / Phase 2 `L-S2-FUNC1` | `blk_seed_fix_rebuild` (source_fix_and_rebuild) |
| 13 | `verification_pending` | `seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25` | `common` | `compiler.seed` | Phase 1 `L-SEED` | `blk_seed_expect_and_stage2` (source_fix_and_rebuild) |
| 14 | `verification_pending` | `selfhosted_lambda_reading_module_value_segfaults_2026-12-23` | `configuration_specific` | `compiler.mir` | Phase 1 `L-MIR-FIX` / Phase 2 `L-S2-FUNC2` | `blk_open` (code_residual) |
| 15 | `verification_pending` | `simpleos_fat32_dir_entry_layout_collision_2026-12-24` | `platform_specific` | `simpleos.fat32` | Phase 2 `L-S2-FUNC2` | `blk_v4a_seed_direntry_collision` (runtime_version) |
| 16 | `verification_pending` | `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19` | `configuration_specific` | `compiler.driver` | Phase 2 `L-S2-RSS` | `blk_vpl4_cli_build_tree_rss` (verification) |
| 17 | `verification_pending` | `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24` | `environment_specific` | `bootstrap.stage2.compiler_tests` | Phase 2 `L-S2-RSS` | `blk_stage34_producer` (producer); `blk_mir_lowering_peak` (implementation) |
| 18 | `verification_pending` | `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16` | `configuration_specific` | `toolchain.bootstrap_seed` | Phase 2 `L-S2-RSS` | none |
| 19 | `verification_pending` | `stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20` | `configuration_specific` | `compiler.frontend.lexer` | Phase 2 `L-S2-RSS` | `blk_vpl4_cli_build` (verification) |
| 20 | `verification_pending` | `stage2_whole_program_mir_memory_growth_2026-11-01` | `configuration_specific` | `compiler.driver` | Phase 2 `L-S2-RSS` | `blk_c21fb_run` (verification) |
| 21 | `verification_pending` | `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18` | `configuration_specific` | `compiler.hir` | Phase 3 `L-S3-SELFHOST` | `blk_w3_l2_stage3_bootstrap_selfhost` (stage_dependency) |
| 22 | `verification_pending` | `stage3_numeric_interpolation_slot_corruption_2026-08-13` | `configuration_specific` | `compiler.backend` | Phase 3 `L-S3-SELFHOST` | `blk_blockid_and_stage3` (verify) |
| 23 | `verification_pending` | `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06` | `configuration_specific` | `toolchain.bootstrap_seed` | Phase 3 `L-S3-SELFHOST` | none |
| 24 | `verification_pending` | `struct_default_field_optional_local_id_2026-12-23` | `?` | `?` | Phase 2 `L-S2-FUNC1` | `blk_r2c3_core_smoke` (stage_dependency) |
| 25 | `blocked` | `text_index_char_compiler_codegen_switch_held_2026-11-03` | `common` | `compiler.mir` | Phase 1 `L-FRONTEND-FIX` / Phase 3 `L-S3-SELFHOST` | `blk_stage3_default_flip_20261227` (verification_dependency) |
| 26 | `verification_pending` | `untyped_lambda_lifted_with_i64_signature_native_2026-12-24` | `common` | `compiler.mir` | Phase 1 `L-MIR-FIX` / Phase 2 `L-S2-FUNC2` | none |
| 27 | `verification_pending` | `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01` | `common` | `apps.browser` | Phase 2 `L-S2-FUNC2` | `blk_r2b_showcase_run` (environment); `blk_web_render_file_gui_e2e_20261217` (compiler_modular_impl) |

## 4. Table C — 12 Explicitly Out-of-Scope Off-Host / Hardware-Blocked Remains

> **Do NOT fabricate passes or close without target-host/hardware receipts.**

| # | Sev | Status | Bug ID | External Requirement |
|---:|---|---|---|---|
| 1 | `P1` | `verification_pending` | `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` | macOS arm64 CI host |
| 2 | `P0` | `verification_pending` | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | Physical StarFive Tigard board |
| 3 | `P1` | `verification_pending` | `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15` | Stage-4 `riscv64` target image |
| 4 | `P1` | `verification_pending` | `seed_emit_object_superlinear_hang_large_module_2026-07-20` | LLVM `riscv32` backend missing on host |
| 5 | `P1` | `verification_pending` | `self_hosted_simpleos_target_native_build_crash_2026-07-11` | SimpleOS x86_64 sysroot + Stage-4 |
| 6 | `P1` | `verification_pending` | `simpleos_ci_stage2_matrix_refused_whole_program_2026-12-22` | 16 GB GitHub Actions CI |
| 7 | `P1` | `verification_pending` | `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` | x86_64 host / `@cfg(x86_64)` + SimpleOS |
| 8 | `P1` | `verification_pending` | `simpleos_x86_64_nvme_start_depends_on_heap_layout_2026-12-23` | SimpleOS x86_64 desktop kernel / OVMF |
| 9 | `P1` | `verification_pending` | `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` | SimpleOS x86_64 / frozen `simple-os` |
| 10 | `P1` | `verification_pending` | `smf_aarch64_elf_relocations_dropped_2026-11-13` | FreeBSD 14.4 arm64 guest |
| 11 | `P1` | `verification_pending` | `stage3_scv_inventory_noncanonical_2026_09_20` | FreeBSD 14.4 amd64 guest |
| 12 | `P1` | `verification_pending` | `windows_stage2_tests_exceed_hosted_job_limit_2026-12-23` | Hosted Windows CI (6h job) |
