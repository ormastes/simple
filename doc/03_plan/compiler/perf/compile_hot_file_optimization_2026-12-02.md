# Compile-time hotspots: per-file ranking and optimization waves

**Target:** release/1.0.0. Inventory revision: 0e6157c2429f55c5a0fa2b5c4bc877c7e9ece2a6.
**Status:** implementation plan; current file ranking contains proxies, not measured individual-file wall times.

## Goal and evidence boundary

Reduce cold and incremental build time without removing language behavior, weakening Rust-like safe array indexing, changing target placement, or requiring an expensive profiling pass in ordinary builds. C/Go build comparisons are end-to-end, with identical fixture and cache conditions and exact executable-output checks. Full compiler rebuild and cross-target qualification are deferred; targeted component builds/tests are allowed.

The retained Linux diagnostic Hello build was 38.429 s cold and 1.111 s exact-cache warm (C 0.337/0.357 s, Go 9.269/0.380 s), based on a provisional P1 artifact, not the newest admitted self-hosted compiler. The release branch has advanced. Do not relabel these as current release qualification.

RC72 progress output contains elapsed_ms, dt_ms and current file, but the delta covers progress batches (such as 64 completions), not isolated file time. Worker receipts in the Phase 2 cache report module, hir_start_ms, hir_done_ms, deps_ready_ms, mir_done_ms, obj_done_ms, status and object. Multiple modules can share a worker/shard interval. Rank actual comparable shard intervals separately from individual-file receipts. Do not divide by shard member count or assign the entire interval to a single file.

## Historical measured work-unit ranking

Windows Phase 2 ladder run 46301005723-r2, cache/phase2/default/hir/mir-queue-8312-0. The 659 successful receipts with nonnegative MIR and object stamps form 158 distinct (mir_done_ms, obj_done_ms) intervals within that run and queue. No singleton interval was found. These are historical shard MIR-to-object elapsed spans, not exclusive CPU time or full file compile time; no file inherits the whole span. Newer retained diagnostic run 46567618681 had no comparable MIR/object stamps.

| Wave | Rank | MIR→object ms | Members | Representative owned modules |
|---|---:|---:|---:|---|
| 1 | 1 | 58,040 | 4 | HIR generated codec, hir_codec, hir_codec_support, target_hir.hir_snapshot |
| 1 | 2 | 32,749 | 18 | SCV core/file_buffer and common CRC32/gzip CRC |
| 1 | 3 | 29,167 | 4 | frontend.generated.ast_semantic_value; module_surface_manifest_evidence_v1, semantic_projection, types |
| 1 | 4 | 25,287 | 4 | common encoding unicode_scalar, IO types, time_utils, types |
| 1 | 5 | 20,609 | 4 | HIR call_arity, cfg_when_marker, expression_components, expression_core |
| 1 | 6 | 18,320 | 4 | common assurance flight_rules; MIR data/JSON; SHA256 contract |
| 1 | 7 | 16,821 | 13 | common declaration/layout attrs, attributes; frontend declaration_intent_v1 |
| 1 | 8 | 15,118 | 4 | HIR module_surface declarations, export_index, selected_exports_v1, source_identity |
| 1 | 9 | 14,319 | 4 | HIR module_callable_types, module_reexport_materialization, hir_phase_profile, sffi_identity |
| 1 | 10 | 13,998 | 4 | HIR value_match_coverage, match_desugaring, union_narrow_arms; MIR verify_levels |
| 2 | 11 | 13,425 | 4 | common loop_resource_account_v1; HIR freeze; MIR loop_module_shape_types_v1, loop_resource_account_v1 |
| 2 | 12 | 13,110 | 4 | frontend module_assembly, flat_pool_packed_v1, flat_ast_bridge; HIR context_helpers |
| 2 | 13 | 12,604 | 4 | frontend primary_expr, manifest_metadata_v1, parser_expr, parser_stmts |
| 2 | 14 | 12,331 | 4 | IO, process_ops, io_runtime, sffi.cli_args |
| 2 | 15 | 11,042 | 4 | backend_types; MIR optimizer mod, pattern cost_model, pattern_dispatch |
| 2 | 16 | 10,823 | 4 | optimization engine, ssa_carrier_guard, var_reassign_analysis, var_reassign_ssa |
| 2 | 17 | 10,615 | 4 | exhaustiveness char_condition, char_int_context; HIR binding_types, statements |
| 2 | 18 | 10,579 | 4 | span_intern_v1; frontend convert_nodes, declaration_intent_v1, parser |
| 2 | 19 | 10,572 | 4 | action_key, io_passes, optimization_passes, crypto SHA256 |
| 2 | 20 | 10,443 | 4 | tiered_jit, general_patterns, optimizer_manifest, pattern_rule_pass |

Selected initial measured lanes: HIR codec/snapshot and AST semantic/module surface projection. SCV/CRC and other shared owners must be coordinated with the current compile/performance sessions before modifying. Re-rank actual individual unit measurements after the opt-in reader is available.
## Source inventory (fallback proxies, not compile times)

| Rank | Largest Simple source (bytes) | Direct import-heavy file (use statements) |
|---:|---|---|
| 1 | src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl (739,988; active other lane) | src/app/cli/p3_groups/group_1.spl (161) |
| 2 | src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl (682,574) | src/compiler/80.driver/driver_aot_native_output.spl (110) |
| 3 | src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl (575,722) | src/compiler/10.frontend/core/parser_stmts.spl (108) |
| 4 | src/lib/nogc_sync_mut/js/engine/interpreter_native.spl (560,281) | src/os/kernel/abi/syscall_shim.spl (108) |
| 5 | src/app/ui.web/html.spl (550,978) | src/compiler/80.driver/driver_hir_pipeline_lowering.spl (94) |

| Rank | Macro reference/update owner (bytes) | Aspect matching/weaving owner (bytes) |
|---:|---|---|
| 1 | src/compiler/10.frontend/cache_artifact/macro_reference_projector.spl (33,270) | src/compiler/10.frontend/core/aop.spl (29,715) |
| 2 | src/compiler/10.frontend/cache_artifact/macro_category_projection_v2.spl (24,987) | src/compiler/50.mir/hwir/aspects.spl (26,176) |
| 3 | src/compiler/00.common/cache_contract/macro_reference_manifest_v1.spl (24,693) | src/compiler/00.common/cache_contract/aspect_match_shard_v1.spl (25,019) |
| 4 | src/compiler/10.frontend/cache_artifact/macro_source_from_parse_v1.spl (19,705) | src/compiler/10.frontend/aspect_registry.spl (21,201) |
| 5 | src/compiler/30.types/macro_checker.spl (19,415) | src/compiler/50.mir/mir_aop_injection.spl (21,047) |

Size and direct imports are cost hypotheses only. An import declaration can contain multiple symbols; direct imports differ from transitive closure. Macro and aspect source sizes rank candidate owners, not expansion or weaving counts. Scope is owned production Simple source (exclude vendored or generated third-party content).

## Measurement and prioritization

1. Reuse native_file_worker_v1.spl worker receipts and existing opt-in compiler and closure timing switches. Normalize monotonic stage intervals, missing/invalid timestamps, exact worker/shard membership, source/compiler/target identity, cache state and failure results. Do not infer file time from a progress batch.
2. Record isolated file work only if the worker has one independently timed unit. For a shard, retain group identity and every member; measure per-phase cost and dependency wait independently. Report worker elapsed, critical path, aggregate CPU work and throughput separately; concurrent worker durations are not additive wall time.
3. Rank top 10 measured work units for wave 1, then next 10 for wave 2; tie-break deterministically by canonical ID. Annotate overlapped intervals and unknowns. For files inside shared expensive shards, record size/import metrics and collect actual fine-grained evidence before claiming a file ranking.
4. Use three diagnostic cache states: cold project with runtime/toolchain caches prepopulated, exact warm no-change build, changed file/macro/aspect input. In each lane record direct process time, per-stage samples, peak memory, output and artifact identity, cache actions and input/output digests. Interleave before/after and retain raw receipts.
5. Select concrete improvements using measured repeated scans, quadratic work, duplicate imports/facade loading, generic instantiation or macro/aspect fanout. Do not mechanically split large files or remove needed imports based on proxy counts. Avoid altering the active compiler backend and linker owners without coordination.

## Direct test cases and acceptance

Use modern step-based SSpec under the existing test owners; real assertions and failure controls. Build receipts/fixture IDs must bind the measured artifact. No fallback/seed run can pass an admitted release gate.

| ID | Fixture / acceptance |
|---|---|
| HOT-01 | Rank 20 actual positive intervals from immutable receipts; stable tie order; preserve worker/shard identities, and exclude incomplete, failed, negative, missing or mixed-source records. |
| HOT-02 | Multi-member shard with shared timestamps must produce one shard interval, never 4 independent file costs; overlapping workers report critical path separately. |
| HOT-03 | One-file actual worker, miss and exact hit; correct artifact output, distinct cache rows, no trace work on default build. |
| HOT-04 | Large dispatch file: equivalent accepted/rejected language corpus, generated MIR/diagnostic parity, no uniform output-only shortcut; record source/parse/lower/compile delta. |
| HOT-05 | Import-heavy owner: required direct and re-exported names resolve, duplicate references do not broaden runtime closure, unsupported route remains rejected; measure actual closure and frontend cost, not declaration count alone. |
| HOT-06 | Macro dependency update: unchanged inputs reuse, changed consumed input invalidates relevant sites, unconsumed input does not spuriously invalidate, duplicate/multi-site ownership and fingerprints remain correct. |
| HOT-07 | Aspect no-match fast path plus matching/nonmatching multi-advice ordering, exclusive/conditional rules, required debug/Spy behavior and incremental invalidation. |
| HOT-08 | Safe array access: normal, boundary, negative-index policy, out-of-bounds, zero-trip, mutation/alias cases; only remove redundant checks with proof. |
| HOT-09 | Targeted one-file/shard cold, warm and edit-lane timings; exact output and provenance before speed admission; no hidden full compiler rebuild. |
| HOT-10 | Affected feature and unrelated representative compile paths stay correct; no material compile/runtime memory or tail regression; report unsupported tests explicitly. |

## Execution waves and ownership

- Measurement lane: rank existing comparable receipts, add opt-in individual-file attribution only where missing.
- Proxy investigation lanes: large MIR expression dispatch, import-heavy AOT output, macro reference projector, frontend AOP. Independent isolated worktrees; no shared checker or codegen overlap.
- Measured wave 1 and 2: assign top measured groups to their existing owners, inspect actual phase bottleneck, use component reproduction and modern SSpec. Re-rank after any measured improvement.
- Integration owner: independently review exact staged tree with Astra, preserve other sessions' dirty files and current branch changes, run focused tests and guarded PR flow on release/1.0.0. Keep unqualified full integration and cross-target gates explicit.

Completion requires a reproducible top-20 measured work-unit report, individual-file measurements where available, evidence-backed fixes and regression tests, merged PRs for accepted improvements, and a current admitted end-to-end C/Go/Simple build comparison when the user authorizes rebuilding. No proxy is a completed timing result.
