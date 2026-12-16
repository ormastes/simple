# Simple 1.0.0 closeout plan 1: Compiler, seed, interpreter, loader and linker — no phase recorded

**Snapshot:** [release/1.0.0 · 6bcef348](https://github.com/ormastes/simple/commit/6bcef3485fe89ca4de571de7e47c8166236903c3), Dec 16, 2026, 14:47 KST. **48 open bugs**: 48 without a phase and 0 already phase-tagged. This is a plan, not a claim that any bug is fixed.

## Work lanes

| Lane | Work and evidence required |
|---|---|
| Rust seed | Reproduce on the exact seed build, distinguish seed interpreter/JIT from self-hosted behavior, add a focused regression, rebuild the seed and show the bootstrap consumer still runs. Do not require a later phase if the faulty path is demonstrably seed-only. |
| Compiler driver | Use one entry and controlled cold/warm/edited caches. Separate discovery, SCV/source admission and compile phases; check artifact correctness and cache invalidation. For timing or memory bugs, record wall time, peak tree RSS, cache state and worker count. |
| Compiler internals | Identify the earliest failing lexer/parser, resolver/type, HIR/MIR or backend boundary. Add a focused positive/negative pair; for native codegen or ABI, build and execute the resulting native program. An interpreter pass is not equivalent. |
| Interpreter, loader and linker | Keep execution modes separate. Verify the actual interpreter result, loaded artifact or linked native executable. Check ABI/provider compatibility, legitimate missing-symbol diagnostics and return/ownership behavior as applicable. Do not count a fallback or a successful link alone as run evidence. |

**Order:** Assign the P1 memory/crash and compiler-correctness cases first. Reproduce on the smallest eligible producer before reserving Phase 3/4. Group activation RSS, single-module JIT/native-build OOM, and HIR re-lowering under one performance measurement lane, but do not merge identities or assume the same fix. For Windows or macOS reproductions, book the matching host in parallel if Linux does not exercise that route. The 48 already phase-tagged bugs in these components are excluded from this document.

## Execution register

Phase is the recorded verification stage, not priority. A blank phase is not a Linux assignment or a waiver. The route column shows recorded selectors, not proof of host coverage. Descriptions are shortened; follow the bug ID (`doc/08_tracking/bug/db/<id>.sdn`) for the full record.

### No phase recorded — 48

| Priority | Bug ID | Component | What needs to be checked | Recorded route |
|---|---|---|---|---|
| P1 | `deployed_selfhost_env_set_miscompile_segv_2026-07-14` | compiler.backend | Tracked release/ pure-Simple CLI SIGSEGVs in setenv: rt_env_set gets a boxed int as char* | execution: native |
| P1 | `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18` | linker | native-build fabricates a WEAK stub for an unimplemented extern fn which returns garbage at runtime | Not recorded |
| P2 | `cross_clang_codegen_broken_2026-07-06` | compiler.backend | Cross clang-20 SIGABRTs on all codegen at -O1 and above | target_os: simpleos; target_arch: x86_64; backend: llvm |
| P2 | `nil_return_non_optional_deferred_2026-10-31` | compiler.backend | nil returned through non-optional return types (deferred set) | Not recorded |
| P2 | `pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13` | compiler.backend | Pure LLVM archive modules redeclare local runtime definitions | backend: llvm; execution: native |
| P2 | `2026-10-30_summary_store_byte_paging_spec_timeout_after_value_q_fix` | compiler.driver | summary_store_byte_paging_spec times out (>900s) once 'value?' parses | Not recorded |
| P2 | `char_literal_lexer_switch_staged_2026-11-03` | compiler.frontend | Staged lexer switch: single-quoted 'x' becomes char-only (ADR-005) | Not recorded |
| P2 | `flat_pool_reader_mir_lowering_spec_slow_2026-11-12` | compiler.frontend | flat_pool_reader_mir_lowering_spec takes 367 s CPU-bound (seed-run) | Not recorded |
| P2 | `resource_decl_and_sffi_attribute_not_parsed_2026-08-07` | compiler.frontend | resource_sffi_pilot_spec stays RED for a structural reason | Not recorded |
| P2 | `option_binding_passed_to_nonoptional_param_accepted_2026-12-13` | compiler.hir | Compiler accepts a T? pattern binding passed to a non-optional T parameter | Not recorded |
| P2 | `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | compiler.mir | Six named blockers (host CLI crash, target payload, guest lld, image manifest, desktop) | target_os: simpleos; environment: qemu |
| P2 | `fn_method_self_mutation_lane_divergence_2026-12-14` | compiler.semantic | Plain fn struct methods mutating self diverge across seed run, self-hosted frontend and native | Not recorded |
| P2 | `iterator_protocol_traits_missing_from_src_lib_2026_12_11` | compiler.semantic | GAP: trait-based iterator protocol missing from src/lib | Not recorded |
| P2 | `char_condition_type_check_staged_2026-11-03` | compiler.types | Staged: char as a condition is a type error per ADR-005 | host_os: linux, macos, windows |
| P2 | `fn_self_mutation_migration_2026-12-14` | compiler.types | Plain fn struct methods mutate self: E1052 skipped on lenient lanes; 376 stores / 91 mutator calls to migrate to me | Not recorded |
| P2 | `deployed_bin_simple_still_seed_2026-08-05` | toolchain.bootstrap_seed | Deployed bin/simple is still the Rust seed, not the self-hosted binary | Not recorded |
| P2 | `jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` | toolchain.bootstrap_seed | Windows: spl_jit_sandbox_install_fault_guard is a stub | host_os: windows; execution: jit |
| P3 | `jit_interpreter_script_main_global_split_2026-12-16` | compiler.backend | JIT interpreter entry context lacks the synthetic-main module-global fix | execution: jit |
| P3 | `linux_riscv32_hosted_unsupported_2026-11-20` | compiler.backend | Hosted riscv32 Linux native-build is unsupported (fail-closed) | host_os: linux; host_arch: riscv32 |
| P3 | `native_struct_closure_capture_hang_2026-06-05` | compiler.backend | native_struct_closure_capture_hang | execution: native |
| P3 | `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` | compiler.backend | .unwrap() on an optional scalar returns the box ADDRESS under baremetal Cranelift | target_os: baremetal; backend: cranelift |
| P3 | `recoverable_unwind_backend_abi_missing_2026-08-25` | compiler.backend | Recoverable unwind backend ABI is incomplete | Not recorded |
| P3 | `simpleos_target_struct_receiver_valid_missing_2026-08-11` | compiler.backend | SimpleOS target codegen lacks rt_struct_receiver_valid | target_os: baremetal |
| P3 | `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | compiler.backend | VHDL manifest verification is blocked by a bootstrap-seed runtime | Not recorded |
| P3 | `compiler_semantic_cache_weakness_audit_2026-09-01` | compiler.driver | Compiler semantic cache weakness audit | Not recorded |
| P3 | `native_build_interpreted_worker_rss_blowup_2026-08-18` | compiler.driver | Interpreted native-build worker blows up in RSS | host_os: linux |
| P3 | `native_build_per_file_driver_overhead_2026-08-21` | compiler.driver | native-build: non-parse driver overhead before and inside the per-file loop | Not recorded |
| P3 | `native_trailing_default_param_guard_three_stage_red_2026-08-17` | compiler.driver | check-native-trailing-default-param.shs red — three stacked causes | Not recorded |
| P3 | `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31` | compiler.driver | POSIX-gated runtime symbols invisible on Windows — real gap is file selection | host_os: windows |
| P3 | `robust_lint_lane_scan_latency_2026-08-21` | compiler.driver | Robust lint lane scan exceeds bounded verification time | Not recorded |
| P3 | `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12` | compiler.driver | semantic_live_execution_r100_v1_spec fails with ScopeGenerationMismatch | Not recorded |
| P3 | `smf_interpret_cache_never_admits_default_writer_rows_2026-12-12` | compiler.driver | Interpret SMF cache never admits a row written by a default writer | Not recorded |
| P3 | `check_gates_remaining_red_2026-09-02` | compiler.frontend | Live bodyless parser parity remains outstanding | Not recorded |
| P3 | `kernel_launch_grammar_no_stream_slot_2026-08-25` | compiler.frontend | Kernel-launch grammar has no stream:/shared: slot | Not recorded |
| P3 | `string_interp_malformed_brace_warning_to_error_2026-11-09` | compiler.frontend | Promote W-STR-BRACE-001 to error (blocked on corpus codemod) | Not recorded |
| P3 | `leak_check_source_hir_spec_timeout_900s_2026_12_12` | compiler.hir | leak_check_source_hir_spec hits the 900s watchdog on the Rust seed | Not recorded |
| P3 | `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12` | compiler.hir | read-only struct receiver copies exhaust registry | Not recorded |
| P3 | `resolve_methods_never_runs_on_real_compile_path_2026-09-01` | compiler.hir | resolve_methods Gap B (HirExpr.type_ never populated) | Not recorded |
| P3 | `native_erased_by_name_method_dispatch_absent_2026-08-18` | compiler.mir | Native/AOT has no erased by-name method dispatch | execution: native |
| P3 | `private_import_visibility_remainder_1312_pairs_2026-11-13` | compiler.resolver | 1312 (module, fn) private-import pairs remain | Not recorded |
| P3 | `undefined_import_called_exits_zero_2026-08-17` | compiler.resolver | Undefined import default stays warn-only | Not recorded |
| P3 | `use_list_names_never_checked_2026-08-04` | compiler.resolver | use-list names default stays warn-only | Not recorded |
| P3 | `boot_layout_a9_board_blocked_2026-09-19` | linker | Boot layout lane A9: board run blocked | Not recorded |
| P3 | `module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13` | loader | module_loader cwd-project-root test fails on Windows | host_os: windows |
| P3 | `bin_simple_is_seed_aarch64_stage3_blocked_2026-09-04` | toolchain.bootstrap_seed | aarch64 host has no deployed bin/simple | host_os: linux; host_arch: aarch64 |
| P3 | `module_resolver_test_single_file_mode_assert_fails_win_2026-12-13` | toolchain.bootstrap_seed | module_resolver test_single_file_mode fails on Windows | host_os: windows |
| P3 | `pipeline_execution_native_tests_missing_win_runtime_bundle_2026-12-13` | toolchain.bootstrap_seed | pipeline::execution native_* tests fail: missing Windows runtime bundle | host_os: windows; target_os: windows; target_arch: x86_64 |
| P3 | `simple_compiler_lib_test_build_memory_2026-12-11` | toolchain.bootstrap_seed | Compiler library test build exceeds the 6 GiB development budget | Not recorded |

## Closure gate

1. Confirm owner, applicability and acceptance route at the branch tip. Reproduce at the smallest eligible phase and turn the failing behavior into a regression. Resolve overlapping IDs by linking evidence, not by silently dropping them.
2. Land the owner fix and run the focused regression plus the affected integrated path. Keep **verification pending** if required evidence is missing. Use the actual host, target, backend and artifact for platform/configuration-specific issues; one eligible Linux pass is sufficient only for a reviewed common route that meets policy.
3. Save the source SHA, artifact/producer digest, environment, execution mode and phase, test or gate ID, executed count and evidence reference. A skip, timeout, fallback, or unresolved contradictory failure is not a pass.
4. Review against `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`. Update only the owning tracker after evidence or a documented non-fix disposition. Recount the source and any destination DB after a transfer.

**Scope across the four files:** The primary queue is all 150 no-phase open bugs. Files 2–4 also list 10 already-tagged bugs in separate sections. The 48 already-tagged compiler/seed/interpreter/loader/linker bugs are outside file 1. No DB records have been changed by this plan.

## Execution (2026-12-16)

Fix lanes run as Fable agents, one draft PR per lane against `release/1.0.0`; each PR gets an independent Fable review and lands only on GO. Results are recorded in the owning bug shards, not here.
