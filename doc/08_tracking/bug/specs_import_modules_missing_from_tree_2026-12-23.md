# 225 spec files import a module that is not in the tree

**Status:** open. The set-aside modules wait for a decision of the user; 43 of the 47 moved imports are repaired; the TRACE32 specs also wait for the user.

A spec whose `use` line names a missing module does not load and executes nothing. Most of these specs are not
tagged, so they are red. No spec was deleted, tagged or changed for this record.

Method (release/1.0.0 at dbf5739d67b, static, no spec was run for it): every `use` line outside doc strings in tracked
`*_spec.spl` files below `test/` and `examples/`, compared with the tracked `.spl` paths. Layer numbers and dots in
directory names are ignored, and skipped directories are allowed (this hid two specs that import `test.feature...`; a
second search over all `test.` imports found no other). Imports of the TRACE32 tools (`app.mcp_t32`,
`app.cmm_lsp`, `app.t32_cli`, `app.t32_lsp_mcp`) are left out; whether they resolve was not checked.

| Cause | Modules | Specs | of these tagged in-development |
|---|---|---|---|
| Set aside on 2026-08-27, never merged again | 134 | 137 | 15 |
| Moved or renamed, only the import was old | 24 | 47 | 38 |
| Removed on purpose with the `40.mono` pass, 2026-10-31 | 17 | 9 | 0 |
| Not in the merge commit and not in 57 sampled branches and tags | 50 | 30 | 14 |
| More than one cause | | 2 | 0 |

## The modules that were set aside

- `e274cd33719af76bfb315a1b046b73140755d5ee` (2026-08-27 23:04 UTC, "merge all share-history worktree branches into
  main") brought the specs and their modules.
- `e9da588ee61` (23:41 UTC) repaired parse errors. 14 of the 134 modules are missing from it on.
- `fcbec1c3b625f073ddbc7f1faa72937346834bad` (23:49 UTC, "restore src/compiler and src/lib to origin for phase 1
  bootstrap") put both directories back to the state of origin, because the merged tree did not build. It deleted 470
  files, 376 of these paths are still missing, and 120 of the 134 modules are among them. It also reverted changes inside files that stayed,
  see `fv2_resolved_vir_coverage_binding_rewound_fcbec1c3b62_2026-11-28.md`.

The message of that commit says that the work is not lost and can be merged again. That did not happen for these paths.
The merged state never built, so bringing a group back is new work with its own review and build, not a repair.
**Until the user decides: restore nothing, tag nothing, delete no spec.** Proposal: try one group first, the RISC-V
`compiler.mir.hwir` modules with their VHDL backends.

Both commits are not ancestors of `main` or `release/1.0.0`. They are kept by local refs, for example
`refs/archive/phase2-retired-accessor-20261030`, `refs/archive/phase2-retired-prescan-20261030` and
`refs/archived-worktrees/*`, which origin does not have. On origin no branch or tag holds them, only pull request refs
such as `refs/pull/29/head`.

## The moved imports, repaired on 2026-12-23

Only import lines are changed, and 18 checks of the TRACE32 specs (below). No tag was removed and no skip added. Two
fixtures of `test/fixtures/remote_jit` had the old path too. Runs with the seed on linux aarch64, before: no case.

| spec | passed / failed |
|---|---|
| `test_runner_mcdc_transport_spec.spl` | 11 / 0 |
| `lean_ir_spec.spl` | 3 / 1 |
| `vhdl_builder_spec.spl` | 4 / 0 |
| `remote_exec_host_spec.spl` | 82 / 0 |
| `baremetal_library_host_spec.spl` | 1 / 0 |
| `mir2_spec.spl`, `mir_spec.spl`, `repro_spec.spl` | 1 / 0, 1 / 0, 67 / 0 |
| `physics_asteroids_spec.spl` | 5 / 0 |
| `driver_framework_module_level_sugar_spec.spl` | 6 / 2 |
| `hardware_spawn_lower_spec.spl` | 50 / 1 |

- `physics_asteroids`, `driver_framework_module_level_sugar` and `hardware_spawn_lower` were listed as "not found". Their
  modules are in the tree under another path.
- `driver_framework_module_level_sugar_spec`: one case used field names that `DriverManifestAttr` does not have (`dclass`,
  `ops`); the spec was wrong and is corrected, now 7 / 1. The red case wants a warning about a module `@driver(...)`
  without operations, but gives the lint an empty module without that attribute. The document for it is
  `doc/03_plan/os/driver/driver_framework_module_level_sugar.md`.
- `hardware_spawn_lower_spec`: a defect in the compiler, repaired, now 51 / 0. See
  `vhdl_unnamed_returns_reported_as_duplicate_2026-12-23.md`.
- `lean_ir_spec`: the red case calls `emit_typed_theorem` of the Lean builder, which exists nowhere and which no document
  names. `doc/05_design/simple_formal_verification_2_0.md` (section "Lean and solver design") asks for the thing behind
  it: a `LeanTheoremIR` that is validated before it is printed. The validation exists (`diagnostic()`); printing does not.
- The 32 TRACE32 specs load now. Without a board: 00 has 1 passed and 4 failed; 01 has 5 failed; 02 has 1 passed and 4
  failed; 10 to 30 stop at the first connection and run no case; 40 and 50 fail (6); the backends pass 18 and fail 14; the
  modes pass 1 and fail 10. Of the passes, 17 check nothing. 30 cases are red because the helper calls `rt_tcp_connect`,
  which no runtime has. What a missing board should mean is the user's decision, with a table in
  `spec_skip_reported_as_pass_2026-11-19.md`. The tags stay until then.
- 18 checks of these specs could not fail when the board answered with an error, for example
  `Err(e): expect("eval failed: {e}").to_contain("eval")`. They are red in that case now. Without a board no result changes.
- The four `std_lib.tooling` specs are not repaired: their modules exist only below `src/compiler_rust/lib/std`.
- The plugin `src/plugins/backend_vhdl/vhdl/mod.spl` itself imports `plugins.backend_vhdl.vhdl.vhdl_hardware_spawn_lower`.
  The file is only in `src/compiler/70.backend/backend/vhdl`. The spec takes it from there; the plugin is not changed.
- `carbon_shared_memory_efficiency_spec.spl` has no import problem but runs no case either: "function arguments: expected
  Comma, found Assign". `gen`, the name of a parameter in it, is reserved, and that is not the only error.

Checks such as `expect("skipped").to_contain("skip")` cannot fail. 106 are left in these specs; the other 165 in 38 spec
files are in `specs_compare_a_text_with_itself_2026-12-23.md`.

## The other causes

- **Moved:** the t32 helpers and the `remote_baremetal` workload (`test/integration`, `test/feature` were renamed),
  the MDSOC entity views (`248cfaddc1b`, file names in snake case), the VHDL and Lean backends (now `src/plugins/backend_vhdl`
  and `src/plugins/backend_lean`), `app.test_runner_new.test_executor_parsing` (`0b6a3e3c552`, a duplicate). Four
  `std_lib.tooling` modules exist only below `src/compiler_rust/lib/std`.
- **Removed on purpose:** `ab9305d783e` and `99751d3aaa9` removed the callers of the `40.mono` pass. These specs test code
  that no longer exists; whoever owns the pass has to decide about them.
- **Not found:** the list names a document for each module that a text search found one for. "Not found" means not in the merge commit and not in
  one branch or tag for every second day from 2026-08-17 on. It does not prove that the module never existed.

## List

A module marked A was set aside, B moved, C removed on purpose, D not found.

### Set aside on 2026-08-27, never merged again (137 specs)

- `test/01_unit/app/io/rt_hal_compiler_stage_lifecycle_spec.spl`: `compiler.mir.rt_hal_stage_test_seam`
- `test/01_unit/app/verify/riscv_add_formal_bundle_spec.spl`: `app.verify.riscv_add_formal_bundle`
- `test/01_unit/app/verify/riscv_scalar_runtime_pipeline_v9_formal_bundle_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_rvfi_formal`
- `test/01_unit/compiler/50.mir/hwir_combinational_composition_spec.spl`: `compiler.mir.hwir.combinational_composition`, `compiler.mir.hwir.riscv_scalar_runtime_control_datapath`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_decode_dispatch_owner_spec.spl`: `compiler.mir.hwir.riscv_scalar_decode_dispatch_owner`, `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_decoded_uop_interface_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_decoder_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoder`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_lsu_owner_spec.spl`: `compiler.backend.riscv_scalar_lsu_owner_to_vhdl`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_pending_provider_owner_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`, `compiler.mir.hwir.riscv_scalar_pending_provider_owner`, `compiler.mir.hwir.riscv_scalar_pending_provider_protocol`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_pending_provider_protocol_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`, `compiler.mir.hwir.riscv_scalar_pending_provider_protocol`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_alpha_fragment_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_alpha_fragment`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_alu_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_alu`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_class_router_v6_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_class_router_v6`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_class_router_v8_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_class_router_v8`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_class_router_v9_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_class_router_v9`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_completion_selector_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_completion_selector`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_completion_selector_v3_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_completion_selector_v3`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_completion_selector_v4_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_completion_selector_v4`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_completion_selector_v5_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_completion_selector_v5`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_control_composition_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_control_composition`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_control_datapath_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_control_datapath`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_control_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_control_datapath`, `compiler.mir.hwir.riscv_scalar_runtime_control_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_csr_admission_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_csr_admission`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_csr_projection_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_csr_admission`, `compiler.mir.hwir.riscv_scalar_runtime_csr_projection`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_csr_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_csr_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_div_admission_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_div_admission`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_div_normalizer_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_div_normalizer`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_div_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_div_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_fence_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_fence_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_global_fault_gate_v6_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_global_fault_gate_v6`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_global_fault_gate_v9_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_global_fault_gate_v9`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_illegal_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_illegal_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_lsu_composition_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_lsu_composition`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_lsu_owner_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_lsu_owner`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_lsu_projection_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`, `compiler.mir.hwir.riscv_scalar_runtime_lsu_projection`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_m_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_m_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_mul_low_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_mul_low_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v3_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v3`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v4_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v4`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v5_direct_prerequisites_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_global_fault_gate_v5`, `compiler.mir.hwir.riscv_scalar_runtime_immediate_adapter_v5`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v5_direct_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v5`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v5_prerequisites_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_class_router_v5`, `compiler.mir.hwir.riscv_scalar_runtime_completion_merge_v5`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v6_direct_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v6`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v6_flat_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v6_flat`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v7_flat_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_class_router_v7`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v7_flat`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v8_flat_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v8_flat`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_pipeline_v9_flat_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v9_flat`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_restoring_divider_datapath_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_restoring_divider_datapath`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_stateful_composition_v2_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_lsu_composition`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_system_provider_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_system_provider`
- `test/01_unit/compiler/50.mir/hwir_riscv_scalar_runtime_v9_admission_scope_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_csr_admission`, `compiler.mir.hwir.riscv_scalar_runtime_csr_provider`, `compiler.mir.hwir.riscv_scalar_runtime_div_admission`, `compiler.mir.hwir.riscv_scalar_runtime_div_normalizer`, `compiler.mir.hwir.riscv_scalar_runtime_m_provider`
- `test/01_unit/compiler/50.mir/hwir_typed_zero_owner_spec.spl`: `compiler.mir.hwir.typed_zero_owner`
- `test/01_unit/compiler/assurance/proof_performance_evidence_spec.spl`: `compiler.common.assurance.proof_performance_evidence`
- `test/01_unit/compiler/assurance/schema_migration_spec.spl`: `compiler.common.assurance.schema_migration`
- `test/01_unit/compiler/backend/combinational_composition_to_vhdl_spec.spl`: `compiler.backend.combinational_composition_to_vhdl`, `compiler.mir.hwir.combinational_composition`
- `test/01_unit/compiler/backend/jit_typed_ir_equivalence_spec.spl`: `compiler.backend.jit_typed_ir`
- `test/01_unit/compiler/backend/jit_typed_ir_reject_spec.spl`: `compiler.backend.jit_typed_ir`
- `test/01_unit/compiler/backend/riscv_scalar_decoder_to_vhdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoder`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_alu_pipeline_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_alu_pipeline_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_alu_pipeline`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_lsu_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_lsu_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_lsu_composition`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v3_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v3_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v3`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v4_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v4_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v4`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v5_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v5_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v5`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v6_flat_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v6_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v6_flat`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v7_flat_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v7_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v7_flat`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v8_flat_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v8_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v8_flat`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v9_flat_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v9_flat`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v9_rvfi_formal_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_rvfi_formal`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_pipeline_v9_rvfi_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_flat_to_vhdl`, `compiler.backend.riscv_scalar_runtime_pipeline_v9_rvfi_to_vhdl`
- `test/01_unit/compiler/backend/riscv_scalar_runtime_stateful_v2_to_vhdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_stateful_v2_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_lsu_composition`
- `test/01_unit/compiler/cache/cache_gc_quota_spec.spl`: `compiler.driver.cache.gc.gc_admission`, `compiler.driver.cache.metadata.cache_metadata`, `compiler.driver.cache.metadata.gc_config`
- `test/01_unit/compiler/cache/cache_gc_safety_spec.spl`: `compiler.driver.cache.gc.gc_admission`, `compiler.driver.cache.gc.gc_eviction`, `compiler.driver.cache.gc.gc_index`, `compiler.driver.cache.gc.gc_mark_sweep`, `compiler.driver.cache.lease.cache_lease`, `compiler.driver.cache.metadata.cache_metadata`, `compiler.driver.cache.metadata.gc_config`
- `test/01_unit/compiler/cache_integration/cache_lookup_spec.spl`: `compiler.driver.cache_integration.cache_explain`, `compiler.driver.cache_integration.cache_lookup`, `compiler.driver.cache_integration.key_wiring`, `compiler.mdsoc.aop_index.join_point_descriptor`, `compiler.mdsoc.aop_index.pointcut_query`, `compiler.mir.incremental.block_key`
- `test/01_unit/compiler/cache_integration/key_wiring_spec.spl`: `compiler.driver.cache_integration.key_wiring`, `compiler.mdsoc.aop_index.join_point_descriptor`, `compiler.mdsoc.aop_index.pointcut_parser`, `compiler.mdsoc.aop_index.pointcut_query`, `compiler.mir.incremental.block_key`
- `test/01_unit/compiler/cache_integration/query_store_spec.spl`: `compiler.driver.cache_integration.key_wiring`, `compiler.driver.query_store.query_db`, `compiler.driver.query_store.query_result_manifest`, `compiler.mdsoc.aop_index.join_point_descriptor`, `compiler.mdsoc.aop_index.pointcut_query`, `compiler.mir.incremental.block_key`
- `test/01_unit/compiler/driver/facet_manifest_authority_adapter_spec.spl`: `compiler.driver.driver_facet_manifest_authority`
- `test/01_unit/compiler/driver/mcdc_boolean_manifest_freeze_spec.spl`: `compiler.loader.mcdc_manifest_section`
- `test/01_unit/compiler/driver/native_mcdc_transport_spec.spl`: `compiler.driver.driver_native_mcdc_transport`, `compiler.loader.native_mcdc_manifest`
- `test/01_unit/compiler/driver/surface_type_encode_lossless_spec.spl`: `compiler.driver.cache.surface_type_encode`
- `test/01_unit/compiler/hir/hir_pattern_tag_runtime_parity_spec.spl`: `compiler.hir.hir_pattern_tags`
- `test/01_unit/compiler/hir/hir_stmt_tag_runtime_parity_spec.spl`: `compiler.hir.hir_stmt_tags`
- `test/01_unit/compiler/loader/aspect_loader_integration_spec.spl`: `compiler.loader.aspect_acquisition`. In development: doc/08_tracking/bug/aspect_mcdc_loader_owners_missing_after_transplant_2026-10-30.md
- `test/01_unit/compiler/loader/mcdc_aspect_binding_spec.spl`: `compiler.loader.mcdc_aspect_binding`, `std.nogc_sync_mut.io.coverage_mcdc`. In development: doc/08_tracking/bug/aspect_mcdc_loader_owners_missing_after_transplant_2026-10-30.md
- `test/01_unit/compiler/loader/mcdc_aspect_pack_payload_spec.spl`: `compiler.loader.mcdc_aspect_pack_payload`. In development: doc/08_tracking/bug/aspect_mcdc_loader_owners_missing_after_transplant_2026-10-30.md
- `test/01_unit/compiler/mir/mcdc_semantic_decision_census_spec.spl`: `compiler.mir.mcdc_decision_census`
- `test/01_unit/compiler/mir/mir_coverage_probe_attachment_spec.spl`: `compiler.mir.mir_coverage`, `compiler.mir.mir_coverage_probe_attachment`, `compiler.mir.mir_coverage_probe_plan`
- `test/01_unit/compiler/mir/mir_coverage_probe_plan_spec.spl`: `compiler.mir.mir_coverage`, `compiler.mir.mir_coverage_probe_plan`
- `test/01_unit/compiler/mir/mir_coverage_spec.spl`: `compiler.mir.mir_coverage`
- `test/01_unit/compiler/mir/mir_declaration_schema_contract_spec.spl`: `compiler.mir.mir_declaration_support`
- `test/01_unit/compiler/mir/mir_used_local_collector_spec.spl`: `compiler.mir.mir_used_local_collector`
- `test/01_unit/compiler/mir/rt_hal_call_abi_proof_spec.spl`: `compiler.mir.rt_hal_call_abi_proof`, `compiler.mir.rt_hal_call_rewrite`
- `test/01_unit/compiler/mir/rt_hal_call_rewrite_spec.spl`: `compiler.mir.rt_hal_call_rewrite`
- `test/01_unit/compiler/semantics/facet_static_binding_spec.spl`: `compiler.semantics.facet_static_binding`
- `test/01_unit/compiler/semantics/rt_hal_assurance_closure_spec.spl`: `compiler.semantics.rt_hal_assurance_closure`
- `test/01_unit/infra/counterpart/compress_counterpart_compare_spec.spl`: `std.nogc_sync_mut.spec.evidence.counterpart.compress_gzip_provider`. In development: Missing std.nogc_sync_mut.spec.evidence.counterpart.compress_gzip_provider module (unresolved default_test_cas
- `test/01_unit/lib/gc_async_mut/web_db_offload/cuda_web_layout_receipt_spec.spl`: `std.gc_async_mut.web_db_offload.cuda_web_layout`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.gc_async_mut.we
- `test/01_unit/lib/gpu/object_vm/gpu_mmu_placement_backends_spec.spl`: `std.gpu.placement_backends.capability`, `std.gpu.placement_backends.production_gap`, `std.gpu.placement_backends.staged`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.gpu.placement_b
- `test/01_unit/lib/http_server/ssr_scalar_owner_loop_contract_spec.spl`: `std.http_server.ssr_scalar_owner_loop`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.http_server.{ss
- `test/01_unit/lib/nogc_sync_mut/io/hal_device_callback_capsule_spec.spl`: `std.nogc_sync_mut.io.hal_device_callback_capsule`. In development: doc/08_tracking/bug/hal_environment_caller_owned_buffer_specs_vs_array_value_semantics_2026-10-30.md (rt_hal_d
- `test/01_unit/lib/rt_hal_exact_byte_codec_owner_spec.spl`: `std.common.rt_hal.exact_type_id`, `std.nogc_sync_mut.rt_hal.exact_byte_codec_owner`, `std.nogc_sync_mut.rt_hal.exact_io_schema`, `std.nogc_sync_mut.rt_hal.exact_shape_program_owner`, `std.nogc_sync_mut.rt_hal.exact_type_identity_owner`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.common.rt_hal.e
- `test/01_unit/lib/rt_hal_exact_io_schema_spec.spl`: `std.common.rt_hal.exact_type_id`, `std.nogc_sync_mut.rt_hal.exact_io_schema`, `std.nogc_sync_mut.rt_hal.exact_type_identity_owner`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.common.rt_hal.e
- `test/01_unit/lib/rt_hal_exact_type_id_spec.spl`: `std.common.rt_hal.exact_type_id`, `std.nogc_sync_mut.rt_hal.exact_type_descriptor_parser`, `std.nogc_sync_mut.rt_hal.exact_type_identity_owner`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.common.rt_hal.e
- `test/01_unit/lib/rt_hal_process_task_arena_spec.spl`: `std.nogc_sync_mut.rt_hal.exact_io_schema`, `std.nogc_sync_mut.rt_hal.exact_io_wire_owner`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.nogc_sync_mut.r
- `test/01_unit/os/apps/servers_user/web_h2_ordered_flow_goaway_spec.spl`: `os.apps.servers_user.web_h2_coordinator_v1`
- `test/01_unit/os/installer/primary_tool_signed_media_provisioner_v1_spec.spl`: `os.installer.primary_tool_signed_media_provisioner_v1`
- `test/01_unit/os/kernel/loader/scr2_native_catalog_policy_v1_spec.spl`: `std.common.structural.execution.scr2_native_catalog_policy_v1_codec`, `std.common.structural.execution.simple_artifact_receipt_v2_codec`
- `test/01_unit/os/kernel/loader/signed_artifact_receipt_boot_policy_v2_spec.spl`: `std.common.structural.execution.simple_artifact_receipt_boot_policy_v2_codec`
- `test/01_unit/os/kernel/loader/signed_artifact_receipt_v2_spec.spl`: `std.common.structural.execution.simple_artifact_receipt_v2_codec`
- `test/02_integration/app/hal_environment_file_executor_spec.spl`: `app.test.hal_environment_file_executor`. In development: doc/08_tracking/bug/hal_environment_caller_owned_buffer_specs_vs_array_value_semantics_2026-10-30.md § "Separa
- `test/02_integration/compiler/riscv_scalar_decoded_uop_skid_ghdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_decode_dispatch_owner`, `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`
- `test/02_integration/compiler/riscv_scalar_decoder_ghdl_spec.spl`: `compiler.backend.riscv_scalar_decoder_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_pending_provider_owner_ghdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`, `compiler.mir.hwir.riscv_scalar_pending_provider_owner`, `compiler.mir.hwir.riscv_scalar_pending_provider_protocol`
- `test/02_integration/compiler/riscv_scalar_runtime_alu_ghdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_alu`
- `test/02_integration/compiler/riscv_scalar_runtime_alu_pipeline_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_alu_pipeline_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_lsu_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_lsu_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_lsu_composition`
- `test/02_integration/compiler/riscv_scalar_runtime_lsu_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_lsu_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_m_provider_ghdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_m_provider`
- `test/02_integration/compiler/riscv_scalar_runtime_mul_low_provider_ghdl_spec.spl`: `compiler.mir.hwir.riscv_scalar_runtime_mul_low_provider`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v3_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v3_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v4_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v4_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v5_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v5_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v5_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v5_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v6_flat_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v6_flat_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v7_flat_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v7_flat_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v8_flat_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v8_flat_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v9_flat_clocked_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_flat_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_pipeline_v9_rvfi_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_rvfi_to_vhdl`
- `test/02_integration/compiler/riscv_scalar_runtime_stateful_v2_ghdl_spec.spl`: `compiler.backend.riscv_scalar_runtime_stateful_v2_to_vhdl`
- `test/02_integration/database/gpu_db_filter_cuda_live_spec.spl`: `std.gc_async_mut.web_db_offload.cuda_db_filter`. In development: Imports unimplemented std.gc_async_mut.web_db_offload.cuda_db_filter module
- `test/03_system/app/hardware/feature/riscv_gen2_runtime_pipeline_v6_zmmul_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v6_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v6_flat`
- `test/03_system/app/hardware/feature/riscv_gen2_runtime_pipeline_v7_im_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v7_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v7_flat`
- `test/03_system/app/hardware/feature/riscv_gen2_runtime_pipeline_v8_csr_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v8_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v8_flat`
- `test/03_system/app/hardware/feature/riscv_gen2_runtime_pipeline_v9_im_zicsr_spec.spl`: `compiler.backend.riscv_scalar_runtime_pipeline_v9_flat_to_vhdl`, `compiler.mir.hwir.riscv_scalar_runtime_pipeline_v9_flat`
- `test/03_system/app/hardware/feature/riscv_gen2_scalar_decoder_spec.spl`: `compiler.backend.riscv_scalar_decoder_to_vhdl`, `compiler.mir.hwir.riscv_scalar_decode_dispatch_owner`, `compiler.mir.hwir.riscv_scalar_decoded_uop_interface`, `compiler.mir.hwir.riscv_scalar_decoder`
- `test/03_system/app/ui_web/feature/secure_web_ssr_interop_spec.spl`: `std.gc_async_mut.gpu.browser_engine.simple_web_ssr_evidence`
- `test/03_system/feature/usage/structured_owner_task_lifecycle_spec.spl`: `std.actor.structured_task_group`, `std.concurrent.structured_task_group`, `std.nogc_async_mut.process_transport.structured_task_group`. In development: Unresolved HIR symbols (StructuredOwnerV1, ActorStructuredTaskGroupV1, StructuredTaskSpecV1, structured_task_w
- `test/03_system/runtime/hal_mission_critical_policy_spec.spl`: `compiler.common.hal.rt_hal_contract`

### Moved or renamed, only the import was old (47 specs, 43 repaired)

- `test/01_unit/app/test_runner_mcdc_transport_spec.spl`: `app.test_runner_new.test_executor_parsing`
- `test/01_unit/compiler/backend/lean_ir_spec.spl`: `compiler.backend.lean_ir`
- `test/01_unit/compiler/backend/vhdl_builder_spec.spl`: `compiler.backend.vhdl.vhdl_builder.VhdlBuilder`, `compiler.backend.vhdl_type_mapper.VhdlTypeMapper`
- `test/02_integration/t32_hw/00_preflight_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/01_power_cycle_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/02_t32_open_close_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/10_session_open_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/11_session_list_info_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/12_core_tools_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/13_cmd_run_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/14_cmm_run_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/15_eval_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/16_error_check_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/17_window_list_describe_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/18_window_open_capture_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/19_resources_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/20_power_cycle_for_new_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/21_field_get_set_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/22_action_list_invoke_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/23_screenshot_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/24_history_tail_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/25_status_snapshot_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/26_cmm_commands_validate_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/27_area_read_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/28_setup_headless_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/29_job_manager_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/30_dialog_tools_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/40_window_reopen_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/50_session_close_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/backends/config_file_spec.spl`: `test.integration.t32_hw.backends._shared_backend_tests`, `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/backends/ctypes_spec.spl`: `test.integration.t32_hw.backends._shared_backend_tests`, `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/backends/python_rcl_spec.spl`: `test.integration.t32_hw.backends._shared_backend_tests`, `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/backends/t32rem_spec.spl`: `test.integration.t32_hw.backends._shared_backend_tests`, `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/modes/compiled_smf_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/02_integration/t32_hw/modes/interpreter_spec.spl`: `test.integration.t32_hw.t32_hw_helpers`. In development: Imports moved test.integration.t32_hw.t32_hw_helpers and empty src/app/debug/remote/types.spl
- `test/03_system/compiler/graph_utils_spec.spl`: `std_lib.tooling.compiler.graph_utils`. In development: Imports retired std_lib.tooling.compiler.graph_utils (only exists under src/compiler_rust/lib/std/src/tooling/
- `test/03_system/compiler/mir_types_spec.spl`: `std_lib.tooling.compiler.mir_types`. In development: Imports retired std_lib.tooling.compiler.mir_types (ParallelBackend/ContractKind absent from src/compiler/50.m
- `test/03_system/compiler/symbol_hash_spec.spl`: `std_lib.tooling.compiler.symbol_hash`. In development: Imports retired std_lib.tooling.compiler.symbol_hash (only exists under src/compiler_rust/lib/std/src/tooling/
- `test/03_system/stdlib/math/tensor_broadcast_spec.spl`: `std_lib.tooling.math.tensor_broadcast`. In development: Imports retired std_lib.tooling.math.tensor_broadcast (only exists under src/compiler_rust/lib/std/src/tooling
- `test/tmp_repro/mir2_spec.spl`: `compiler.mdsoc.transform.feature.mir_to_backend.entity_view.MirProgram`
- `test/tmp_repro/mir_spec.spl`: `compiler.mdsoc.transform.feature.backend_to_linker.entity_view.ObjectFileView`, `compiler.mdsoc.transform.feature.hir_to_mir.entity_view.HirView`, `compiler.mdsoc.transform.feature.lexing_to_parsing.entity_view.TokenStreamView`, `compiler.mdsoc.transform.feature.loading_to_parsing.entity_view.LoadedModuleView`, `compiler.mdsoc.transform.feature.mir_to_backend.entity_view.MirDebugInfo`, `compiler.mdsoc.transform.feature.mir_to_backend.entity_view.MirProgram`, `compiler.mdsoc.transform.feature.mir_to_optimizer.entity_view.MirOptView`, `compiler.mdsoc.transform.feature.typing_to_hir.entity_view.TypedAstView`
- `test/tmp_repro/repro_spec.spl`: `compiler.mdsoc.transform.feature.backend_to_linker.entity_view.ObjectFileView`, `compiler.mdsoc.transform.feature.hir_to_mir.entity_view.HirView`, `compiler.mdsoc.transform.feature.lexing_to_parsing.entity_view.TokenStreamView`, `compiler.mdsoc.transform.feature.loading_to_parsing.entity_view.LoadedModuleView`, `compiler.mdsoc.transform.feature.mir_to_backend.entity_view.MirDebugInfo`, `compiler.mdsoc.transform.feature.mir_to_backend.entity_view.MirProgram`, `compiler.mdsoc.transform.feature.mir_to_optimizer.entity_view.MirOptView`, `compiler.mdsoc.transform.feature.typing_to_hir.entity_view.TypedAstView`
- `test/01_unit/compiler/vhdl/hardware_spawn_lower_spec.spl`: `plugins.backend_vhdl.vhdl.vhdl_hardware_spawn_lower`
- `test/03_system/engine/physics_asteroids_spec.spl`: `std.nogc_sync_mut.engine.physics.simple.query.overlap`, `std.nogc_sync_mut.engine.physics.simple.query.raycast2d`
- `test/03_system/plan_acceptance/driver_framework_module_level_sugar_spec.spl`: `compiler.20.hir.hir_definitions`, `compiler.50.mir.synthetic_driver_codegen`
- `test/01_unit/lib/remote_exec/remote_exec_host_spec.spl`: `test.feature.app.remote_baremetal.remote_baremetal_library_workload`
- `test/02_integration/remote_jit/baremetal_library_host_spec.spl`: `test.feature.app.remote_baremetal.remote_baremetal_library_workload`

### Removed on purpose with the 40.mono pass, 2026-10-31 (9 specs)

- `test/01_unit/app/cli/native_build_mir_selective_admission_spec.spl`: `app.cli.native_build_mir_selective_admission`
- `test/01_unit/compiler/80.driver/compiler_driver_identity_release_spec.spl`: `compiler.driver.cache.driver_hir_archive_current_boundary_v1`, `compiler.driver.cache.driver_hir_archive_semantic_prerequisite_v1`, `compiler.driver.driver_hir_archive_production_controller_v1`
- `test/01_unit/compiler/cache/cold_hir_module_capture_v1_spec.spl`: `compiler.driver.cache.driver_cold_hir_module_capture_v1`
- `test/01_unit/compiler/cache/cold_hir_source_capture_plan_v1_spec.spl`: `compiler.driver.cache.driver_cold_hir_source_capture_plan_v1`
- `test/01_unit/compiler/driver/generic_instance_object_producer_v1_spec.spl`: `compiler.driver.cache.generic_specialization_list_v1`, `compiler.driver.driver_build.generic_instance_object_producer_v1`, `compiler.driver.driver_build.native_file_worker_instances_v1`
- `test/01_unit/compiler/driver/module_tldr_macro_imports_spec.spl`: `compiler.driver.cache.generic_spec_rr_producer_v1`
- `test/01_unit/compiler/driver/native_file_worker_instances_v1_spec.spl`: `compiler.driver.cache.generic_instance_build_plan_v1`, `compiler.driver.cache.generic_specialization_list_v1`, `compiler.driver.driver_build.native_file_worker_instances_v1`
- `test/01_unit/compiler/driver/native_mir_selective_bundle_spec.spl`: `compiler.driver.driver_build.native_mir_selective_bundle_v1`, `compiler.driver.driver_build.native_mir_selective_manifest_envelope_v1`, `compiler.driver.driver_mir_selective_producer_v1`
- `test/01_unit/compiler/driver/native_mir_selective_worker_spec.spl`: `compiler.driver.driver_build.native_mir_selective_bundle_v1`, `compiler.driver.driver_mir_selective_eligibility_v1`, `compiler.driver.driver_mir_selective_producer_v1`, `compiler.driver.driver_mir_selective_worker_v1`

### Not in the merge commit and not in 57 sampled branches and tags (30 specs)

- `test/01_unit/app/cli/lsp_query_worker_protocol_spec.spl`: `app.cli.lsp_query_worker` No plan names it.
- `test/01_unit/app/lifecycle_spec.spl`: `nogc_sync_mut.src.app.config`, `nogc_sync_mut.src.app.lifecycle`, `nogc_sync_mut.src.app.runner` No plan names it.
- `test/01_unit/app/platform_spec.spl`: `nogc_sync_mut.src.app.config` No plan names it.
- `test/01_unit/app/test/chrome_component_renderer_parity/performance_spec.spl`: `app.test.chrome_component_renderer_parity.performance` No plan names it.
- `test/01_unit/app/tooling/probability_utils_spec.spl`: `std.probability_utils` Named in: `doc/01_research/compiler/duplication/phase1_stdlib_utils_duplicates.md`.
- `test/01_unit/app/tooling/todo_parser_spec.spl`: `tooling.ParseError`, `tooling.ParseResult`, `tooling.TodoItem` Named in: `doc/05_design/app/ui/markdown_todo_skip_design.md`.
- `test/01_unit/compiler/cache/semantic_phase_live_capability_adapters_v1_spec.spl`: `compiler.driver.cache.gateway.declaration_phase_live_capability_v1`, `compiler.driver.cache.gateway.macro_phase_live_capability_v1`, `compiler.driver.cache.gateway.syntax_phase_live_capability_v1`, `compiler.driver.cache.gateway.trait_phase_live_capability_v1`, `compiler.driver.cache.gateway.type_phase_live_capability_v1` Named in: `doc/03_plan/release/1.0.0/completion_s1_frontend_source_routes_2026-12-09.sdn`.
- `test/01_unit/compiler/cache/three_payload_worker_admission_v2_spec.spl`: `compiler.driver.cache.gateway.three_payload_compile_coordinator_v2` No plan names it.
- `test/01_unit/compiler/mdsoc/pipeline_integration_spec.spl`: `compiler.mdsoc.feature.cache.cache_port` No plan names it.
- `test/01_unit/compiler/perf/demand_compile_counters_spec.spl`: `app.perf.demand_compile_receipt`, `app.spipe.testing` Named in: `doc/03_plan/agent_tasks/demand_driven_smf_compile_pipeline.md`.
- `test/01_unit/hardware/rv32imac/rv32_alu_spec.spl`: `hardware.rv32imac.core.rv32_execute.alu_execute`, `hardware.rv32imac.pkg.rv32_types_pkg`. In development: Imports removed/unimplemented hardware.rv32imac.core.rv32_execute and rv32_types_pkg modules Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/01_unit/hardware/rv32imac/rv32_muldiv_spec.spl`: `hardware.rv32imac.ext.rv32_muldiv.muldiv_execute`, `hardware.rv32imac.pkg.rv32_types_pkg`. In development: Imports removed/unimplemented hardware.rv32imac.ext.rv32_muldiv and rv32_types_pkg modules Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/01_unit/hardware/rv32imac/rv32_pipeline_spec.spl`: `hardware.rv32imac.core.rv32_pipeline_ctrl`, `hardware.rv32imac.pkg.rv32_types_pkg`. In development: Imports removed/unimplemented hardware.rv32imac.* pipeline and types modules Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/01_unit/hardware/rv32imac/rv32_regfile_spec.spl`: `hardware.rv32imac.core.rv32_regfile.Rv32RegFile`. In development: Imports removed/unimplemented hardware.rv32imac.core.rv32_regfile module Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/01_unit/lib/debug/remote/t32_ffi/t32_version_detect_spec.spl`: `std.debug.remote.t32_ffi.t32_execute`, `std.debug.remote.t32_ffi.t32_notify`, `std.debug.remote.t32_ffi.t32_version_detect`. In development: doc/08_tracking/bug/lib_specs_import_133_modules_that_do_not_exist_2026-08-04.md — missing std.debug.remote.t3 No plan names it.
- `test/01_unit/os/drivers/audio/hda_pcm_pack_spec.spl`: `std.common.audio.pcm_i16`. In development: no reason given No plan names it.
- `test/02_integration/app/demand_compile_profile_integration_spec.spl`: `app.compiler_service.demand_profile`, `app.mcp.demand_compile_profile`, `app.simple_lsp_mcp.demand_compile_profile`, `app.test_daemon.demand_profile` Named in: `doc/03_plan/agent_tasks/demand_driven_smf_compile_pipeline.md`.
- `test/02_integration/compiler/demand_compile_observability_integration_spec.spl`: `app.perf.demand_compile_receipt`, `app.spipe.testing`. In development: Imports unimplemented app.perf.demand_compile_receipt module Named in: `doc/03_plan/agent_tasks/demand_driven_smf_compile_pipeline.md`.
- `test/02_integration/hardware/rv32gc/rv32_linux_platform_contract_spec.spl`: `hardware.rv32gc.top.rv32_soc`. In development: Imports unimplemented hardware.rv32gc.* modules (src/hardware/rv32gc does not exist) Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/02_integration/hardware/rv32imac/rv32_core_smoke_spec.spl`: `hardware.rv32gc.core.rv32_regfile.Rv32RegFile`. In development: Imports unimplemented hardware.rv32gc.* modules (src/hardware/rv32gc does not exist) Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/02_integration/hardware/rv32imac/rv32_hello_world_spec.spl`: `hardware.rv32gc.mem.rv32_bus.Rv32Bus`, `hardware.rv32gc.mem.rv32_ram.Rv32Ram`, `hardware.rv32gc.periph.rv32_clint.Rv32Clint`, `hardware.rv32gc.periph.rv32_uart`. In development: Imports unimplemented hardware.rv32gc.* modules (src/hardware/rv32gc does not exist) Named in: `doc/01_research/domain/riscv_gen2_production_audit_2026-07-27.md`.
- `test/02_integration/lib/std/doctest/discovery_spec.spl`: `std.doctest.discovery`. In development: no reason given Named in: `doc/03_plan/app/spipe/sspec_traceability_migration_map.md`.
- `test/02_integration/rv32_multi_backend_boot_spec.spl`: `test.helpers.riscv_encode`, `timing.hybrid_sim`, `timing.types`. In development: Imports nonexistent test.helpers.riscv_encode helper module Named in: `doc/03_plan/agent_tasks/simple_os_rv64_native_build_timeout.md`.
- `test/03_system/coverage/coverage_build_spec.spl`: `compiler.driver.build.coverage`. In development: Imports nonexistent compiler.driver.build.coverage (src/compiler/80.driver/build/ does not exist on release/1. Named in: `doc/02_requirements/language/features/coverage_system_tests.md`.
- `test/03_system/infrastructure/perf_optimization_spec.spl`: `lib.common.collections.persistent_dict`, `lib.common.collections.persistent_vec` Named in: `doc/01_research/compiler/performance/performance_optimization_plan.md`.
- `test/03_system/lib/database/postgres_mimic_server_spec.spl`: `std.database.deployment` Named in: `doc/01_research/local/postgres_mimic_server.md`.
- `test/03_system/performance/persistent_collections_mir_opt_perf_spec.spl`: `lib.common.collections.persistent_dict`, `lib.common.collections.persistent_vec` Named in: `doc/01_research/compiler/performance/performance_optimization_plan.md`.
- `test/03_system/security/security_aop_spec.spl`: `common.ui.capability_config` No plan names it.
- `test/05_perf/compiler/demand_compile_pipeline_perf_spec.spl`: `app.spipe.testing` Named in: `doc/03_plan/agent_tasks/demand_driven_smf_compile_pipeline.md`.
- `test/05_perf/simple_cross_language_perf_acceptance_v1_spec.spl`: `app.test.l10_collector.contracts`, `app.test.l10_collector.protocol`. In development: Imports app.test.* excluded from compilation by driver_entry_closure_core. No plan names it.

### More than one cause (2 specs)

- `test/01_unit/compiler/linker/linker_context_spec.spl`: `compiler.backend.compilation_context` (D), `compiler.backend.linker.linker_context` (C)
- `test/02_integration/compiler/facet_manifest_parser_context_spec.spl`: `compiler.driver.driver_manifest_parser_context` (A), `compiler.loader.pack_file_snapshot` (D)
