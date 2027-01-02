# Wave Q Lane 2 — Imported Struct-Param Elision Across TLDR, Skeleton, and `file-worker-unit-reuse` (2027-01-02)

- **Bug ID:** `[P1]` `struct_param_copied_when_callee_is_imported_2026-12-31`
- **Lane / Branch:** `rel100-wQ-lane2` (`work/rel100-wQ-lane2`, base `origin/release/1.0.0`)
- **Host Environment:** `linux_x86_64`
- **Seed Binary:** `/home/yoon/dev/wt-rel100-wA-coord/build/stage2_wO_out/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple` (`sha256sum`: `265b2a6bda7a30e70189f4800369222729193e8449a6d5b218e38fcd49614a7c`)
- **Status Policy:** Held honestly at `status=verification_pending` with blocker `blk_wQ_lane2_stage2_rebuild_imported_struct_param_tldr_reuse` awaiting the next Stage-2 pure-Simple LLVM rebuild (`S2_WQ`) + live `native-build --backend llvm` verification.

---

## Root Cause (Live `S2_WO` Failure Analysis)

During Wave O Phase 2 live verification on admitted `S2_WO` (`f72882f35e`), default `file->obj` `native-build --backend llvm` STILL emitted `__simple_m6_clone_*` (`CLONES=1`) in `reader` and scaled linearly `O(N)` on `qty.spl + main.spl` (both default TLDR mode and `SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`) because PR `#22995` failed closed on all three live `file-worker` code paths:

1. **TLDR-imported surfaces (`driver_unit_tldr_imports_v1.spl` / `module_surface_from_tldr_v1.spl`):** Built `ModuleSurface` from bodyless `pass` stubs with `source_index = -2`, leaving `rsf_summary_digest_v1 == ""` and zero `MODULE_SURFACE_CALLEE_RSF_HARMLESS_V1` flags.
2. **Skeleton / `worker_mode == 1` surfaces (`driver_source_parse_selected.spl`):** Unconditionally set `surface_bodies_blanked = true` and `encoded_source_index = -2` whenever `worker_mode == 1` (even when `surface_text == source_content`), and left skeleton-parsed surfaces without AST-derived RSF overlays.
3. **`file-worker-unit-reuse` gate & cache key (`driver_hir_pipeline_lowering.spl`, `driver_pipeline_lowering.spl`, `returned_struct_free_structs_v1.spl`, `native_file_worker_incremental_io_v1.spl`):** `file_worker_inc_iface_digest_v1` hashed only body-stripped `driver_native_source_interface_text` (ignoring `rsf_summary_digest_v1`), forcing `#22995` to disable RSF propagation whenever `SIMPLE_FILE_WORKER_REUSE` or `SIMPLE_FILE_WORKER_INC_*` was set.

---

## Fix Summary

1. **Validated Wire Codec, Fail-Closed Overlay, and Transient Promotion (`compiler_hir`):**
   - `src/compiler/20.hir/hir_lowering/module_surface_rsf_harmless_v1.spl`: Added `module_surface_rsf_encode_from_module_v1`, `module_surface_rsf_encode_from_surface_v1`, `module_surface_rsf_encoded_valid_v1`, `module_surface_rsf_digest_from_encoded_v1`, and `module_surface_apply_rsf_encoded_v1`. Wire decoder strictly validates header (`rsf-summary-v1`), `fn:`/`meth:` keys, states (`1`/`2`), `imp:<mod>:<name>` deps, and exact `settled_flags` consistency, failing closed on any corruption or `nogc_strict`/mocked/placeholder/frozen surface.
   - `src/compiler/20.hir/hir_lowering/module_surface_registry.spl`: Promoted non-empty post-freeze `surface.rsf_summary_digest_v1` in `module_surface_promote_freeze_names` so registry freeze scope teardown never leaves a dangling digest string in native Stage-2 builds.
2. **Content-Addressed RSF Summary Sidecar Cache (`compiler_driver`):**
   - `src/compiler/80.driver/cache/module_rsf_summary_cache_v1.spl` (registered in `src/compiler/source_inventory.lock`): Caches AST-derived RSF summaries in `<tldr_root>/.rsf/<source_sha256>.rsf` (atomically published via `tldr_publish_v1`, verified by exact `source: <sha256>` + `module_surface_rsf_encoded_valid_v1`) plus a transient-scope-safe process memo.
3. **TLDR & Skeleton `file-worker` Propagation (`compiler_driver`):**
   - `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl`: On `.rsf` cache hit, parses the TLDR stub and overlays verified RSF summaries via `module_surface_apply_rsf_encoded_v1` (zero extra parses). On `.rsf` cache miss for a TLDR-admitted module containing functions, parses the verified full source once inside the active transient scope via `module_surface_from_module(..., 0)` (preserving single-parse count) and publishes `<tldr_root>/.rsf/` for subsequent workers; falls back fail-closed to the blanked TLDR stub on any parse error. Direct `module_surface_from_tldr_v1` without source remains fail-closed (`rsf_summary_digest_v1 == ""`).
   - `src/compiler/80.driver/driver_source_parse_selected.spl`: Removed unconditional `worker_mode == 1` blanking when `surface_text == source_content`; publishes `.rsf` on full-source parses and overlays verified `.rsf` summaries onto `worker_mode == 1` skeleton surfaces. Placeholders (`worker_mode == 2`) and frozen stub routes remain fail-closed.
4. **Unit-Reuse `.o` Cache Key Invalidation & Selective Gate Unblock (`compiler_driver`, `compiler_mir`):**
   - `src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl`: Added `file_worker_inc_iface_digest_for_text_v1` folding `rsf-harmless-v1:<rsf_summary_digest>` into `file_worker_inc_iface_digest_v1` and both `prepare`/`finish` paths. Harmless body edits (`k + 1` -> `k + 2`) preserve `iface_digest` and unit-reuse `cache_key`; flipping a callee from harmless to mutating (`G = G + k; k + 1`, identical signature + globals) changes `iface_digest`, changes consumer `file_worker_inc_unit_cache_key_for_input_v1`, and forces `file_worker_inc_select_v1` to recompile the consumer.
   - `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`, `src/compiler/80.driver/driver_pipeline_lowering.spl`, `src/compiler/50.mir/_MirLowering/returned_struct_free_structs_v1.spl`: Admitted `SIMPLE_FILE_WORKER_REUSE` and `SIMPLE_FILE_WORKER_INC_*` while keeping `library_mode`, `SIMPLE_LIBRARY_UNIT_OWN_PATHS`, and unqualified `SIMPLE_NATIVE_PRELOWER_CACHE=1` failed-closed.

---

## Verification Matrix (Seed Test Suite)

| Spec | Result | Notes |
|------|--------|-------|
| `test/01_unit/compiler/mir/struct_param_imported_callee_tldr_reuse_spec.spl` | **4/4 PASS** | New repro+prevention: TLDR cold/warm `.rsf` + `SIMPLE_FILE_WORKER_REUSE` + zero foreign HIR (`CLONES=0` harmless, `CLONES>0` mutating), skeleton overlay + forged wire rejection, `file_worker_inc_unit_cache_key_for_input_v1` & `file_worker_inc_select_v1` invalidation on harmless->mutating flip, collision poisoning |
| `test/01_unit/compiler/mir/struct_param_imported_callee_file_obj_spec.spl` | **5/5 PASS** | Unit-scoped 2-file/3-module/fresh/method elision, stateful fail-closed, digest stability/invalidation, reuse admission + `SIMPLE_LIBRARY_UNIT_OWN_PATHS`/`SIMPLE_NATIVE_PRELOWER_CACHE=1` fail-closed |
| `test/01_unit/compiler/mir/struct_param_imported_callee_repro_spec.spl` | **2/2 PASS** | Existing native reproducer |
| `test/01_unit/compiler/mir/struct_param_imported_callee_prevention_spec.spl` | **5/5 PASS** | Existing native prevention matrix |
| `test/01_unit/compiler/hir/module_surface_projection_digest_identity_spec.spl` | **7/7 PASS** | Legacy `module-surface-semantic-v1` digest preservation |
| `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl` | **16/16 PASS** | Module surface semantic projection invariants |
| `test/01_unit/compiler/mir/val_record_read_before_write_spec.spl` | **3/3 PASS** | Read-before-write struct param safety |
| `test/01_unit/compiler/driver/unit_tldr_plan_transient_scope_spec.spl` | **3/3 PASS** | Single-parse bound (`calls_after - calls_before < 2`) & transient scope cleanliness |
| `test/01_unit/compiler/driver/tldr_stub_parse_cache_spec.spl` | **2/2 PASS** | Direct `module_surface_from_tldr_v1` stub cache |
| `test/01_unit/compiler/driver/native_file_worker_incremental_v1_spec.spl` | **17/17 PASS** | Incremental planner selection & manifest encoding |
| `test/01_unit/compiler/driver/native_file_worker_incremental_receipt_io_spec.spl` | **2/2 PASS** | Unit reuse receipt SDN persistence & cache keys |
| `test/01_unit/compiler/driver/native_file_worker_incremental_io_v1_spec.spl` | **25/25 PASS** | Incremental coordinator prepare/finish/commit I/O |
