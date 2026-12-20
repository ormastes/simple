# Remaining performance acceptance: integrated SSpec matrix

Status: TEST_BLOCKED pending source-matched host producer and runner admission. Inventory revision 879f159a34ab4ccc868119d06c6721566d3fe9a4. This is a finite verification plan, not evidence of executed tests.

The existing performance plan and top-20 outcome report remain authoritative for component measurements and prior negative results. The following exact specs were identified from the parent-to-merge changes for the landed PRs. This matrix covers the 33 unique files from the 31 selected minimal/loader/runtime/algorithm/hotspot PRs, not every repository test. Existing component controls do not count as integrated SSpec results. The typed-array hot path spec is deduplicated across both runtime access changes.

## Admission and execution

1. Use a current source-matched, admitted self-hosted compiler and full CLI/test runner; record executable SHA-256, source Git revision, target, actual Hello execution receipt and runner admission. No seed or fallback substitution. If running on a newer source revision, re-resolve the listed spec paths and retain exact blob IDs.
2. Materialize the source closure in a separate immutable source checkout. On Windows, use the canonical bootstrap materialized-startup receipt path and native validation; tracked symlink placeholders are not valid aliases. Preserve private cache, temporary and user-storage roots; never write into an unrelated active bootstrap source/cache.
3. Execute each requested file once via the existing runner, with the actual full CLI route `<admitted-simple> test <path> --mode=interpreter --unstable --assert-ran --no-cache --no-db --no-session-daemon --sequential --format=text` or the admitted standalone test-runner equivalent without the `test` prefix. Use finite per-file timeout and invocation-owned logs; continue independent rows after failures. Use at most one SSpec execution lane concurrently with the host build/testing capacity allocation.
4. Retain exact argv, source/artifact digests, stdout/stderr, exit status, actual executed/passed/failed counts, blocked/skipped/pending or timeout states. Require a positive file-owned verdict and terminal summary agreeing on actual passed counts for a PASS. Do not treat source listing or static assertions as executed. Separate preflight/coverage admission failure, assertion failure, crash and timeout from no-execution state.
5. Native AOT acceptance is a separate lane: use the existing `--native-backend=llvm|cranelift` route with ordered provider roots and compiler/runner receipt validation from native_test_binary_workflow.md. Interpreter SSpec success does not establish native codegen or target execution. Native compiler/runtime benchmarks retain their own performance and exact-output receipts.
6. Run focused TDD for actual failures: observed RED before a fix, scoped implementation and exact GREEN; maintain real SSpec checks, independent Astra review, and guarded release PR. Do not re-run unchanged passing tests. Mark blocked or unavailable when the required source/producer route is absent.

## Inventory

| PR | Existing executable SSpec | Acceptance requirement |
|---|---|---|
| 13581 | `test/01_unit/compiler/backend/native_layout_spec.spl` | Native layout target facts, deterministic emitted placement |
| 13588 | `test/03_system/app/compiler/feature/startup_measurement_admission_spec.spl` | Direct monotonic startup, missing metric state and exact output |
| 13589 | `test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl` | M00/M10/M20/M30 exact output and argv fixtures |
| 13590 | `test/01_unit/app/cli/execution_intent_resolution_spec.spl` | Strict JIT refusal and interpreter intent |
| 13590 | `test/02_integration/app/cli/execution_intent_source_routes_spec.spl` | Execution mode source-route acceptance |
| 13593 | `test/01_unit/compiler/loader/smf_group_batch_load_spec.spl` | SMF batch relocation/mapping partition |
| 13594 | `test/05_perf/cross_language_suite/matched_text_bytes_spec.spl` | A07/A08 matched text bytes and UTF8 traversal |
| 13596 | `test/05_perf/cross_language_suite/matched_array_u32_spec.spl` | A02 safe matched array reduction |
| 13596 | `test/05_perf/cross_language_suite/matched_lcg_u32_spec.spl` | A01 fixed-width recurrence |
| 13596 | `test/05_perf/cross_language_suite/matched_oracle_contract_spec.spl` | Independent cross-language correctness oracle |
| 13598 | `test/05_perf/cross_language_suite/matched_csr_bfs_spec.spl` | A11 matched CSR traversal |
| 13598 | `test/05_perf/cross_language_suite/matched_sort_i32_spec.spl` | A04 matched sort contract |
| 13599 | `test/01_unit/lib/tiny/tiny_tui_reuse_spec.spl` | Tiny TUI canonical behavior and clipping |
| 13601 | `test/01_unit/runtime/startup_argument_filter_spec.spl` | Actual startup argument ownership/filter behavior |
| 13623+13633 | `test/01_unit/runtime/typed_words_hot_read_spec.spl` | Typed and generic array hot-path mutation/bounds |
| 13654 | `test/01_unit/runtime/literal_intern_sparse_spec.spl` | Growable literal intern table, identity and OOM behavior |
| 13656 | `test/01_unit/compiler/frontend/aop_weaving_config_spec.spl` | Aspect matching/diagnostics/order |
| 13658 | `test/01_unit/compiler/hir/generic_projection_draft_v2_spec.spl` | Shared inherent method projection; independent roots |
| 13660 | `test/01_unit/compiler/cache/macro_reference_projector_spec.spl` | Macro dependency projection, invalidation and exact identity |
| 13662 | `test/01_unit/compiler/80.driver/aot_native_output_import_edges_spec.spl` | Consolidated import declaration and provider edges |
| 13666 | `test/03_system/app/compiler/feature/native_file_receipt_rank_spec.spl` | Positive file-worker attribution and rank20 |
| 13671 | `test/01_unit/lib/scv/scv_object_field_spec.spl` | SCV field parsing precedence, boundary and exact value |
| 13673 | `test/01_unit/compiler/hir/call_site_arity_spec.spl` | Positional arity default/order and safe bounds |
| 13675 | `test/01_unit/compiler/mir/mir_json_escape_spec.spl` | Canonical JSON control and Unicode escapes |
| 13676 | `test/01_unit/compiler/frontend/declaration_intent_index_v1_spec.spl` | Declaration category/modifier validation and duplicate precedence |
| 13677 | `test/01_unit/compiler/hir/module_surface_selected_exports_v1_spec.spl` | Export glob chains/cycles/ambiguity and order |
| 13679 | `test/01_unit/compiler/hir/exhaustiveness/value_match_membership_index_spec.spl` | Exhaustive match membership order and guards |
| 13681 | `test/01_unit/compiler/frontend/octal_literal_digit_parse_source_spec.spl` | Nondecimal integer parser behavior |
| 13682 | `test/01_unit/compiler/mir_opt/var_reassign_analysis_spec.spl` | SSA local intersection and phi predecessor identity |
| 13683 | `test/01_unit/compiler/cache/action_key_macro_header_spec.spl` | Cache action-key header and digest identity |
| 13684 | `test/01_unit/compiler/hir/if_val_payload_owner_spec.spl` | HIR binding selection and optional projection |
| 13689 | `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl` | JIT scanner exact facts and counters |
| 13692 | `test/01_unit/compiler/mir/loop_module_shape_schema_v1_spec.spl` | 173-tag loop shape baseline schema acceptance |

## Current verdict

33 selected files; 0 integrated executions in this campaign; passed 0, failed 0, not run 33. Prior native component controls remain separately reported. This row is updated only from an actual admitted run receipt.
