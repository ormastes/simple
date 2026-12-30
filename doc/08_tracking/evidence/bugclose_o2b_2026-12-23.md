# Bug closure lane O2b, 2026-12-23

Host thor, linux aarch64. Branch `work/rel100-bugclose-o2b-20261223`, cut from release/1.0.0
at afb344b7d0d and merged with it again at the end. The runs below are from before that merge,
except where it says so. An independent review approved the branch after changes. The scope of the closed rows was assessed by
this lane; that is what `reviewed` with this file as reference means.

Binaries:

- **old seed**: `bin/local/simple` of 2026-12-05, sha256 `7822808ad2d7...`.
- **new seed**: sha256 `0e6f67906e5c...`, built by lane vp-l1 from 77e27fb6bfb. The source is cited as
  bb43da844e1, which is on release/1.0.0: its `src/compiler_rust` and `src/runtime` trees are
  identical to those of 77e27fb6bfb (compared by tree id). That the tree was clean was worked out
  afterwards; it was not recorded when the seed was built. The source contains the fixes
  3980b941a28 (dict literal), 8b7ddcf10d4 (placeholder) and 9d53fd32459 (mkdirat).
- **S2A**, **S2B**: Stage 2 from eefba6a212f and 92c632e24ed.

No compiler, seed or runtime was built from these commits. Compiler and library sources ran as
source on a seed. The C runtime changes were compiled with clang 23 and run in a test program.

## Closed

| Row | Spec | With the fix | Without it |
|---|---|---|---|
| scv_identity_correction_not_atomic_2026-12-22 | test/01_unit/compiler/driver/scv_identity_correction_recovery_spec.spl | 7/7, new seed | 0/5 (without the last two) |
| same | test/01_unit/compiler/driver/scv_identity_correction_write_failure_spec.spl | 6/6, new seed | 0/5 (without the delete example) |
| seed_interpolation_reads_int_dict_literal_as_format_2026-12-22 | test/01_unit/compiler/parser/fstring_brace_reader_spec.spl | 3/3, new seed | 0/3, old seed |
| same | test/01_unit/bugs/f64_contains_and_format_spec_spec.spl | 14/14, new seed | 5/14, old seed |

In the receipts of the seed row, `source_sha` 1294737be32 is the commit of this lane that the specs
ran at. It is not the source of the seed. The reproducer is 0/3 on `bin/local/simple` until that
seed is replaced.

The two seed specs pass with `SIMPLE_EXECUTION_MODE` set to `interpret` and to `jit`. They fail
on the seed that is in `bin/local` today.

### Identity corrections

link, unlink, split and merge first write `.scv/meta/identity_pending`: the command, its result
line, and the text and offset of every write that follows. The file is deleted after the last
write. The next writer finds it and repeats the writes, so a retry prints the result of the first
try. A pending file that is cut off or cannot be replayed stops all identity writes; the
message names the file and the way out (`doc/05_design/app/tools/scv.md`, "Unfinished identity
correction"). A split or merge that another writer finished before the retry answers `already
recorded`; an unlink in that case answers that no id is at the path, and a link is logged twice. A
retried split with a comma in a path is not compared, and answers that the id is terminal. Each example runs the four commands; writes to the pending file, the rows, the edges and
the corrections log and the delete of the pending file are each made to fail; the delete fails
through a function that the spec passes in, the others through a directory in the way. A crash is imitated by stopping after a step, not by
killing a process. The directory is not synced after the rename or the delete, so a loss of power is
not covered. An older compiler does not know the pending file and ignores it.

## Fixed in source, row still open

| Row | Spec | With the fix | Without it |
|---|---|---|---|
| credentials_from_clock_or_source_text_2026-12-23 | test/01_unit/app/debug_broker/broker_tokens_random_spec.spl | 2/2 | 0/2 |
| process_run_reads_child_output_without_limit_2026-12-23 | test/01_unit/runtime/process_limits_runtime_spec.spl | 1/1 | its harness fails |
| file_handle_no_follow_writable_open_missing_2026-12-22 | test/01_unit/lib/fs_driver/file_block_device_open_race_spec.spl | 3/3 | 1/2 (without the third) |
| cli_depgraph_routed_to_missing_app_2026-12-22 | test/01_unit/app/cli/pure_simple_tool_dispatch_reachability_spec.spl | 4/4 | not run |

### Tokens

Stored formats do not change: the tokens live as long as one process or one transfer. The default
`secret_key` of the web framework is now empty, but nothing in the tree reads that field. CSRF and
password reset already refused an empty key. The JWT middleware did not: it accepted a token signed
with an empty key. It now refuses, and signs nothing. `auth_token_strict_base64url_spec` is 12/12
with that fix and 11/12 without it. `jwt_sign_hs256` and `jwt_verify_hs256` in `std.common.jwt`
still take an empty key.

### Block-device open

The one-call open is used on Linux aarch64, x86_64 and riscv64. The riscv64 flags are those of
`asm-generic/fcntl.h`, which its `asm/fcntl.h` includes; they were not run on riscv64. Any other
Linux architecture keeps the check followed by the open, and is not protected against the race;
the caller is not told.

### Privilege-dropping spawn

Another lane landed the same fix in 9819084e73c, with a native run as uid 0. The merge keeps that
version; the version of this branch and its spec are gone, and with them a table row for
`rt_path_normalize` that was wrong. `text_extern_abi_seed_parity_spec` is 5/5 after the merge.
In `boxed_text_extern_abi_source_spec` three expected source lines were stale and now match the code.
`cargo check --release --bin simple` passed at d257c70c1cb; it covers the Rust edit in `driver/src/main.rs`.

### Child output and pids

The test program of the C runtime runs with a 64 KiB limit and with `kill` replaced by a recorder.
Unfixed, it ends with `panic: out of memory` on endless output. The real limit is 256 MiB on one stream, on POSIX only; the Windows path stays unlimited.
The child is not killed at the limit: one that ignores SIGPIPE, or stops writing without ending,
keeps the caller waiting. The buffer no longer doubles past the limit (it reached 512 MiB). A program that needs more from one child
now gets an error. The C compile
gate passes (495 files) and the out-of-memory test still passes.
The check of a pid above INT32_MAX landed from another lane at the same time (1ace898b134); the
merge keeps that version.

### Block-device open

A shell swaps the path between a file, a link and nothing. Without the fix 4 of 3545 opens
followed the link, and an empty file was made. Both specs also pass with `SIMPLE_EXECUTION_MODE=jit` on the new seed. A compiled program was not tested: S2A did not finish compiling one in 500 s.
file_block_device_spec is 14/14. `file_block_device_owner_contract_spec` is 0/3 with and without
the change; it describes a class and an open mode that do not exist yet.

## Regressions run

Old seed, with the fixes: debug_broker owner_loop 3/3, worker_default_isolation 2/2,
owner_worker_isolation 3/3; bootstrap_builder transport 3/3, transport_identity 5/5; SCV
split_live_path 2/2, writer_lock_prevention 2/2, writer_lock_repro 1/1, file_identity 16/16,
identity_corrections 7/7; privdrop_v1 16/16; text_extern_abi_ptr_len_registry 5/5;
retained_file_metadata_record 3/3, retained_file_windows_abi 2/2. identity_merge 3/3 (after the review again: two examples in one run, which then met its 900 s limit, and the third alone). New seed: 14 session, CSRF and web_framework specs, 98 examples, all pass.
No new direct `rt_*` call: 6537 at the base and at the tip. The recorded baseline of 6290 was
already exceeded at the base.

## Checked, no change

- option_narrow_trait_field: compiled with S2B, `compile --format=native --backend=cranelift`. `var`, `val` and `guarded_none` are right and `none_traps` is refused, as wanted. `trait_opt` and `trait_opt_call` are refused although the native spec wants them built. The guard on a `val` does not carry over to `var parent = active`.
- seed_interp_mkdirat: 5/7 on the new seed, no missing extern. One failure is an approval window of 60 s that ran out; the other is an unexplained `local_lock_leaf_invalid`.
- llvm_backend_specs: S2B stops at `describe "...", tag: [...]:` with a parse error in the first spec. The run was ended there.
- bug_add: S2A and the old seed read the flags and exit 1.
- seed_placeholder_nested_call: right on the new seed in both modes; the row waits for a deployed seed.
- jit_interpreter_keys_compiled_code: the row's program is right on S2B; it was not checked that anything was compiled.

## Triage of the 74 rows

The group is what a row needed when this lane read it. Rows outside the first two groups were
sorted by reading the row and its last log line, not by running anything.

| Group | Rows |
|---|---|
| Fixable here | 11 |
| Already fixed, evidence missing | 6 |
| Needs a compiler, seed or runtime rebuild | 20 |
| Needs another host or set-up | 8 |
| Audit, census or programme | 17 |
| Owner decision | 12 |

### Fixable here

| Row | Note |
|---|---|
| credentials_from_clock_or_source_text_2026-12-23 | broker and builder tokens fixed; payment vault and llm_caret are frozen, portal login needs a design |
| privspawn_text_arguments_refused_in_compiled_code_2026-12-23 | fixed on release/1.0.0 by another lane while this one ran; its row waits for the JIT |
| process_run_reads_child_output_without_limit_2026-12-23 | C runtime fixed; Rust seed runtime and a child with endless error output remain |
| file_handle_no_follow_writable_open_missing_2026-12-22 | fixed on Linux; other systems keep the race |
| scv_identity_correction_not_atomic_2026-12-22 | closed |
| cli_depgraph_routed_to_missing_app_2026-12-22 | entry removed from the seed source; needs a rebuilt seed |
| std_init_bare_export_of_reexported_name_unbound_2026-12-22 | 22 facade files left, no caller fails today |
| jit_interpreter_keys_compiled_code_by_bare_name_2026-12-22 | the row's program is right on S2B in three modes, so the fault is still not reproduced |
| nil_return_non_optional_deferred_2026-10-31 | batch work in steps |
| status_zero_callers_left_alone_2026-12-23 | the fix belongs in the linker refusal list |
| seed_interp_mkdirat_extern_missing_2026-12-23 | the extern works on a rebuilt seed; its spec is 5/7 there, not green |

### Already fixed, evidence missing

| Row | Note |
|---|---|
| seed_interpolation_reads_int_dict_literal_as_format_2026-12-22 | closed with a seed built after the fix |
| seed_placeholder_nested_call_in_interpolation_2026-12-23 | passes on a rebuilt seed in both modes; the row also asks for deployment |
| bug_add_rc78_ignores_flags_2026-12-23 | S2A reads the flags and exits 1; no full CLI newer than rc.78 to test |
| llvm_backend_specs_hidden_failures_2026-12-22 | S2B cannot parse one of the eight specs; no receipt |
| option_narrow_trait_field_assign_empty_owner_2026-11-29 | the wanted refusal works on S2B; two fixtures are refused that the spec wants built, a decision is needed |
| native_u8_array_repeat_literal_word_per_element_2026-12-23 | closed on release/1.0.0 after this branch was cut |

### Needs a compiler, seed or runtime rebuild

| Row | Note |
|---|---|
| BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017 | wrong char at run time; compiler fix, then a new Stage 2 |
| llvm_optional_narrow_slot_keeps_wide_2026-12-22 | lowering of lane O1 |
| llvm_function_operators_call_missing_runtime_2026-12-22 | lowering of lane O1 |
| native_primitive_to_i64_ufcs_collision_2026-07-24 | needs a new Stage 2 or 3 |
| native_untyped_return_fn_drops_tail_value_2026-09-13 | wrong on the self-hosted LLVM lane |
| native_erased_by_name_method_dispatch_absent_2026-08-18 | needs an object-model change |
| resource_decl_and_sffi_attribute_not_parsed_2026-08-07 | parser work in seed and compiler |
| seed_native_module_alias_constructor_2026-12-22 | Rust seed code generation |
| seed_runtime_cache_misses_most_headers_2026-12-23 | Rust seed cache key |
| seed_extern_drift_test_five_unregistered_2026-12-23 | Rust seed extern table |
| seed_jit_option_wrapper_per_call_not_released_2026-12-22 | Rust seed JIT |
| seed_unreachable_format_spec_code_2026-12-23 | dead code in the Rust seed |
| panic_exit_hangs_while_thread_reads_stdin_2026-12-23 | C runtime; the open part needs Windows too |
| table_aes_remaining_in_c_runtime_2026-12-23 | C runtime rewrite and rebuild |
| full_cli_static_fast_path_link_closure_2026-09-03 | full CLI link |
| native_build_fixed_cost_floor_hides_incrementality_2026-08-08 | measured on built compilers |
| native_build_per_file_driver_overhead_2026-08-21 | measured on built compilers |
| simple_frontend_profile_runtime_unavailable_2026-09-03 | needs a release runtime with profiling |
| wm_native_regression_gate_blocked_2026-07-29 | needs a source-current compiler |
| prores_cuda_aot_preflight_no_receipt_2026-12-22 | CUDA native build on the GB10 |

### Needs another host or set-up

| Row | Note |
|---|---|
| hosted_wm_glyph_oracle_uncalibratable_2026-08-01 | x86_64 with an X11 display |
| retained_manual_system_link_old_seed_abi_2026_10_25 | macOS |
| seed_arm_debug_spy_acceptance_native_build_lane_2026-12-16 | timed out on Linux x86_64 |
| thor_linux_aarch64_container_and_ssh_lanes_blocked_2026-12-19 | host privileges and SSH setup |
| native_build_interpreted_worker_rss_blowup_2026-08-18 | a Linux host with 12 GiB for one run |
| riscv_gen2_qualification_receipt_authority_2026-08-12 | GHDL run with a Stage 4 |
| tiny_ui_web_wm_integration_blockers_2026-08-14 | native run of a full CLI |
| wp18_taclebench_import_blocked_by_network_fetch_2026-08-07 | network fetch is blocked here |

### Audit, census or programme

| Row | Note |
|---|---|
| specs_assert_against_nonexistent_product_paths_2026-08-10 | 126 specs |
| vacuous_spec_corpus_census_and_inert_assertion_forms_2026-08-02 | spec census |
| architecture_rule_audit_2026-08-10 | also waits for a policy on Perl and Python |
| arity_census_reaudit_declaration_side_defects_2026-08-04 | census |
| check_script_wiring_orphans_2026-08-01 | 549 baselined scripts |
| check_scripts_vacuity_census_2026-08-17 | census |
| compiler_semantic_cache_weakness_audit_2026-09-01 | audit |
| fake_gate_audit_2026-08-11 | audit |
| gate_oracle_soundness_census_2026-08-11 | census |
| formal_verification_2_0_execution_linkage_and_test_runtime | programme |
| preexisting_main_gate_debt_blocking_all_prs_2026-08-31 | gate debt |
| scv_distributed_textual_db_missing_production_boundaries_2026-09-13 | programme |
| simple_web_html_layout_renderer_layout_paint_coverage_gap_2026-08-07 | coverage programme |
| spipe005_residual_assertion_free_examples_2026-08-01 | about 188 files |
| squashed_snapshot_e274cd33719_gutted_81_files_2026-09-07 | 9 of 81 files were unrestored on 2026-11-29 |
| stale_snapshot_clobber_4edef8fab8e_2026-08-26 | 290 absent, 260 rewound files |
| verification_layer_orphans_and_dangling_refs_2026-08-02 | census |

### Owner decision

| Row | Note |
|---|---|
| compiler_product_set_aside_by_merge_rollback_never_relanded_2026-12-22 | port or retire, per group |
| f32_unsuffixed_literal_width_interp_vs_compiled_2026-12-22 | language rule |
| fn_self_mutation_migration_2026-12-14 | deferred past 1.0.0 |
| rc_releases_without_linux_x86_64_package_2026-12-23 | release retention rule |
| linux_riscv32_hosted_unsupported_2026-11-20 | in or out of 1.0 |
| lsp_tree_handlers_unreached_undeclared_types_2026-12-23 | connect or delete |
| private_import_visibility_remainder_1312_pairs_2026-11-13 | deferred past 1.0.0 |
| resolve_methods_never_runs_on_real_compile_path_2026-09-01 | deferred past 1.0.0 |
| string_interp_malformed_brace_warning_to_error_2026-11-09 | deferred past 1.0.0 |
| theme_snapshot_catalog_review_hard_stop_2026-07-27 | catalogue review |
| undefined_import_called_exits_zero_2026-08-17 | default not flipped, census too large |
| use_list_names_never_checked_2026-08-04 | default not flipped, census too large |
