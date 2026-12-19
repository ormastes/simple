# `release/1.0.0` No-Bootstrap, Non-QEMU/Vulkan/CUDA/SimpleOS Parallel Carbon Closure Plan (2026-12-19)

**Base SHA:** `5e148303bae56e4b7d2a67a10274367f72cb6ee9` (`origin/release/1.0.0`)  
**Host:** `thor` (`linux_aarch64_thor`)  
**Branch / Coordinator Worktree:** `work/rel100-noboot-carbon-closures-20261219` (`/home/yoon/dev/simple-wt-noboot-coord`)  
**Planner Model:** Gemini Carbon  

## Host Capability Gate
- **Available on `thor`:** `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple` (SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`), `/home/yoon/.cargo/bin/cargo` + `rustc`, `/usr/bin/cc`, `sh`, `python3`, `git` (2.43.0), `gh`.
- **Unavailable (excluded from closures):** QEMU, Vulkan (`ERROR_INCOMPATIBLE_DRIVER`), CUDA (`cuInit` = 100 `CUDA_ERROR_NO_DEVICE`), SimpleOS QEMU boot, Docker/Podman/outbound SSH, Windows/macOS/FreeBSD, and multi-hour pure-Simple Stage-2/3/4 bootstrap.

## Parallel Disjoint Lanes

| Lane | Worktree | Scope |
|------|----------|-------|
| `L1-ci-scripts` | `/home/yoon/dev/simple-wt-noboot-L1` | 5 CI/scripts/SCV bugs (`tracking_seal_drift_after_release_merge_2026-12-11`, `rt_gate_never_existed_on_origin_hook_requires_it_2026-08-18`, `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16`, `scv_fast_import_optional_data_lf_ends_commit_2026-12-19`, `scv_cold_init_redone_after_killed_run_2026-12-16`) + read-only audit of TODOs `#1288, #1529, #463, #910, #1253, #1315` |
| `L2-rust-seed-verify` | `/home/yoon/dev/simple-wt-noboot-L2` | 9 Rust-seed/JIT/parser bugs (`match_arm_enum_variants_not_scoped_2026-12-05`, `seed_interpreter_array_sort_by_missing_2026-11-04`, `seed_jit_spawned_thread_never_runs_join_segv_2026-11-09`, `seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27`, `seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28`, `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`, `test_runner_drops_example_names_after_21_2026_11_10`, `interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30`, `asm_block_form_discards_operand_constraints_2026-09-01`) |
| `L3-pure-simple-verify` | `/home/yoon/dev/simple-wt-noboot-L3` | 8 pure-Simple verification bugs (`seed_run_public_summary_projector_cannot_order_2026-10-24`, `smf_manifest_written_but_never_verified_2026-08-17`, `interface_param_name_flagged_as_common_mistake_2026-12-12`, `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11`, `image_wrapper_close_needs_live_handle_fixture_2026-08-07`, `a174_aggregate_receiver_provenance_2026_10_16`, `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209`, `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209`) |
| `L4-open-fixes` | `/home/yoon/dev/simple-wt-noboot-L4` | 5 open pure-Simple/script/tracking bugs (`semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`, `html_css_full_goal_fixture_render_credit_2026-11-30`, `seed_closure_captured_struct_field_replacement_not_visible_2026-12-16`, `dead_try_catch_unwind_ir_scaffolding_cleanup_2026-12-17`, `stray_vgate_probe_tag_2026-09-07`) + read-only audit of TODOs `#1518, #1549, #1566` |

## Deconfliction & Tracking v2 §9 Rules
- Workers never edit monolithic `doc/08_tracking/todo/todo_db.sdn` or `doc/08_tracking/bug/bug_db.sdn`.
- Workers reseal every edited bug shard with `sh scripts/check/reseal-sdn-crc32.shs <file.sdn>` and verify a single `.xxh3_*.csm` sidecar.
- Every `closed` transition requires `confidence=reviewed`, non-`unknown` `applicability` (non-empty `root_owner_ref` + `review_ref` for `common`), `>= 1` acceptance criterion, zero `fail` receipts on active criteria, valid `pass` receipt (`source_sha`, `artifact_digest`, `executed_count > 0`, `environment_id=linux_aarch64_thor`, `evidence_ref`), and `bug_disposition=fixed` (or explicit non-fix terminal disposition where genuinely applicable).
- Any item still gated on Stage-2/3/4 pure-Simple bootstrap, QEMU, Vulkan, CUDA, SimpleOS, Windows/macOS/FreeBSD, or unavailable hardware stays `HELD` with concrete `bug_blockers` and fresh sub-gate receipts.
