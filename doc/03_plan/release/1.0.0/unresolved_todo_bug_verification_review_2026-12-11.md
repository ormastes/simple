# Pending verification discrepancy review — 2026-12-11

Pin: `8ac7f4678e47cbf39f936863a10c5d6cf2729627`; scope: the 21
report-status discrepancy IDs explicitly flagged in the original release
decision. Evidence is the current canonical merged tracker, the corresponding
reports and their named prior receipts, not newly executed product tests.

All 21 remain verification-pending in the canonical release DB. The following
dispositions identify the next evidence gate without acquiring claims or
crediting an unverified fix. Existing owners take precedence.

| ID | Retained evidence and next gate |
|---|---|
| caret_cs_host_provider_exports_2026_10_11 | Nov 11 native fixture passed using Rust producer; Nov 13 tracker still requires native qualification. Hold for Stage 3 producer fixture and distinct prevention spec. |
| hir_lambda_param_hint_outlives_module_scope_2026-11-14 | Dec 7 seed specs 3/3 and 7/7; hold for Stage 2 rebuild past #9056 and original stage acceptance. |
| pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09 | Existing waiting_verify claim antigravity-win-rel100-736605f6; reconcile accepted language contract and exact producer evidence with that lane. |
| browser_engine_css_contain_size_unimplemented_2026-08-08 | Nov 6 real GUI rendering system spec 7/7 and unit spec 4/4 on Rust seed. Hold for admitted self-hosted renderer spec execution. |
| cuda_lane_conflates_svmg_budget_sentinel_with_device_timeout_2026-08-09 | Dec 9 GB10 live conformance and sentinel specs reported PASS; retain receipt, confirm exact producer identity and original live acceptance before closure. |
| cuda_resident_session_missing_mapped_memory_and_watchdog_sffi_2026-08-07 | GB10/Thor evidence covers bindings, watchdog and isolated probe. Remaining production single-launch session integration explicitly required by the historical report, retain whole record. |
| cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26 | Rust runtime 18/18 and live GB10 interpreter/JIT acceptance reported; seed-only lane, owner done. Obtain exact rebuilt seed/source/digest receipt and distinct linked close evidence from GPU/seed owner; no forced product substitution. |
| dot_question_returns_optional_but_25_sites_return_it_as_bool_2026-08-09 | Source census/checker verification recorded; two named Stage 3 SimpleOS builds still lack receipts. Hold whole row. |
| interpreter_bytes_u64_false_green_memory_2026-08-11 | Report says fixed, tracker retained unresolved review and historical fixing claim. Confirm current owner, required interpreter and memory measurement evidence; no closure inferred from header. |
| js_engine_es2015_parser_gaps_2026-07-05 | Source fix #6789 and historical spec cited; retain original conformance acceptance on admitted runner. |
| lean_native_constructor_default_argument_2026_10_21 | Subsequent source and unit fixes supersede Nov 13 NOT-FIXED assessment, but report still records one failing Lean source guard. Reconcile failing criterion and native producer gate before closure. |
| native_build_cache_scope_key_renders_corrupt_persistent_cache_2026-08-08 | Waiting_verify claim; previous sweep did not execute required native/cache measurement. Obtain actual matching artifact. |
| native_build_cross_module_result_payload_struct_name_collision_2026-08-09 | Source resolution recorded; previous sweep had no matching binary run. Require original native regression against admitted producer. |
| native_cli_run_std_hardware_brace_import_unresolved_2026-07-24 | Last lifecycle review unexecuted; preserve target CLI/import acceptance requirement. |
| native_entry_closure_common_import_type_loss_2026-07-27 | Source assertions hold, runtime acceptance not executed; require native entry closure run. |
| native_result_enum_unwrap_err_2026_10_18 | Nov 13 source/seed evidence 2/2, explicit Phase 2/3 native gate; owner waiting_verify. |
| optional_try_nominal_owner_missing_2026_10_21 | #6304 root fix and seed spec 2/2, explicit rebuilt producer/actual-owner acceptance including persistence remains. |
| test_daemon_freezes_env_binary_override_dead_2026-08-02 | Last tracking row repair is metadata recovery, not execution; confirm live admitted daemon acceptance with owner. |
| ui_c1_unit_nil_type_aliases_native_2026_10_16 | Nov 13 source/seed spec 8/8, Phase 2/3 native fixture still required; owner waiting_verify. |
| cuda_interpreter_f64_compute_ops_sentinel_2026_11_26 | Rust seed interpreter/JIT unit and GB10 live receipts reported; owner done. Obtain exact seed/source digest and close-evidence receipt; registration index itself is not a test receipt. |
| cuda_lane_arena_guard_init_intermittent_failure_2026-11-26 | Dec 9 reported 50/50 live GB10 runs plus two regression specs; confirm exact tested binary/source identity and whether the original required runtime is admitted. |

Astra additionally reviewed the CSS, Caret, CUDA resident and optional payload
records. Its independent review confirmed all four hold decisions under
the release product/runtime requirements. The historical receipt is preserved
rather than re-running green checks or relaxing the artifact requirement.

Other open-report candidates reviewed in the same pass: the compiler Rust
library failure census retains a newer explicit hold because native-project
tests were excluded from the targeted Dec 11 pass; the broken class mutation
record retains other acceptance cases; the CLI diagnostics row still lacks an
admitted deployed runner. Do not infer a closed status from a terminal word
in a report header.

Current outcome: 21 recorded holds, zero new terminal transitions in this
batch. The prior ARM64 obsolete retirement is a separate candidate, not a
verification credit.
