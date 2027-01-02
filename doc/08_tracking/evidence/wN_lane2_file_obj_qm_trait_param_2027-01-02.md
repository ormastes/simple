# Wave N Lane 2 — Pure-Simple `file->obj` / Cross-Module Compiler Fixes Evidence (2027-01-02)

- **Lane:** `rel100-wN-lane2` (`work/rel100-wN-lane2-file-obj-qm-trait-param`, base `origin/release/1.0.0`)
- **Host Environment:** `linux_x86_64`
- **Rust Seed Binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256sum`: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Baseline Stage-2 Binary (`S2_WL`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wL_out/stage2/x86_64-unknown-linux-gnu/simple` (`source_sha=bc55a4a803`, `sha256sum`: `e22c3cbe25d2aae11e8c1639d913d65d454dcb84371bf51c2cc5d05fa5add227`)
- **Status Policy:** All 3 bugs remain honestly in `status=verification_pending` pending the next Stage-2 pure-Simple LLVM rebuild + live verification.

---

## 1. `[P2]` `question_mark_in_plain_return_function_2026-12-31`

### Root Cause
- In `HmInferContext` / `HmProjectTypeLayerV1` (`src/compiler/30.types/type_infer/`), imported types registered `declared_type_fields` (with foreign-symbol rebasing via `_rebase_foreign_type_v1`), but `_register_owner_method_aliases` skipped `declared_type_method_symbols` for foreign modules (`include_local_sym_ids=false`) and never recorded declared method return types.
- In `infer_method_call` (`inference_expr_calls.spl`), calls to methods on imported classes (`s.get_table("a")?` and `self.s.get_table("a")?`) were absent from `self.env` and fell through to `Ok(self.fresh_var(span))`, so `note_try_error_v1` saw an unresolved `Infer` operand and emitted zero `[E-RETURN-TYPE] (?)` diagnostics.
- Additionally, standalone surface-loader `simple check` (`src/app/check/semantic_surface_loader.spl`) did not populate `declared_type_fields` or `declared_type_method_returns` from `ModuleSurfacesByName`.

### Fix
- Added `declared_type_method_returns` to `HmProjectTypeLayerV1` and `HmInferContext` (`type_infer_types.spl`, `project_type_index_v1.spl`), populated by `_register_owner_method_return_aliases` in `inference_control.spl` (with foreign symbol rebasing via `_rebase_foreign_type_v1` / `_record_foreign_field_type_syms_v1`).
- Updated `infer_method_call` (`inference_expr_calls.spl`) to consult `_type_method_return_known_v1` / `_type_method_return_at_v1` (and local `declared_type_method_returns`) for `Option` and `Result` method return types.
- Updated `src/app/check/semantic_surface_loader.spl` to populate `declared_type_fields` and `declared_type_method_returns` from `ModuleSurfacesByName` before `infer_module(hir)`.

### Verification
- `test/01_unit/compiler/type_infer/question_mark_in_plain_function_repro_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/type_infer/question_mark_imported_method_operand_spec.spl`: **4/4 PASS** (driver `HmProjectTypeIndexV1` Option & Result imported param+field refusals, valid Option/Result prevention, and `check_semantic_with_module_surfaces` param+field refusal)
- `test/01_unit/compiler/types/project_type_index_incremental_spec.spl`: **5/5 PASS**

---

## 2. `[P2]` `struct_cycle_through_trait_object_copied_whole_2026-12-31`

### Root Cause
- In the 4-module separate-compilation `file->obj` probe (`mod_a`, `mod_b`, `mod_c`, `mod_d`, `main`), each impl unit compiles in its own `file-worker` seeing ONLY its own direct imports (`mod_b -> {mod_a}`, `mod_c -> {mod_a}`, `mod_d -> {mod_a}`).
- No single unit's `native_trait_implementations` sees the full cycle `A -> Tr1? -> B -> Tr2? -> C -> Tr3? -> D -> A`, so static BFS in `_trait_type_reaches_copy_chain_v1` cannot distinguish cyclic `mod_b` from non-cyclic `mod_b1` (`B -> Tr2? -> C`), causing quadratic copying (`1,798,476 kB` RSS at `N=800`).

### Fix
- Added a per-thunk private mutable `i64` re-entrancy guard static (`__simple_trait_copy_guard_<sha256>`) inside `native_trait_copy_thunk` (`src/compiler/50.mir/_MirLowering/native_trait_thunks.spl`) using `MirInstKind.LoadGlobal` / `MirInstKind.StoreGlobal`:
  - Entry checks `guard != 0`; if active (re-entered during a cyclic trait-object copy), returns `data` unchanged in O(1).
  - Otherwise sets `guard = 1`, performs the deep struct copy, clears `guard = 0`, and returns the copied pointer.
- Filtered `trait_vtable_syms` in `src/compiler/50.mir/_MirLowering/function_lowering.spl` to `not ts.is_mutable` so mutable guard statics are never misclassified as vtables.

### Verification
- `test/01_unit/compiler/mir/struct_cycle_through_trait_object_file_obj_spec.spl`: **2/2 PASS**
  - Isolated 4-module `N=800` under `SIMPLE_MEM_HARDEN=1`: output `799`, Max RSS **`8,048 kB`** (`< 30,000 kB`, down **223x** from `1,798,476 kB`).
  - Isolated non-cyclic `mod_b1 -> Tr2? -> mod_c1` (`Hidden?` + `[Hidden]`): output **`42,142`** (deep-copy value isolation preserved).
- `test/01_unit/compiler/mir/struct_cycle_through_trait_object_repro_spec.spl`: **2/2 PASS** (`2,724 kB` / `5,836 kB`).
- `test/01_unit/compiler/mir/struct_cycle_through_trait_object_prevention_spec.spl`: **7/7 PASS**.

---

## 3. `[P1]` `struct_param_copied_when_callee_is_imported_2026-12-31`

### Root Cause
- In default `file->obj` unit-scoped builds (`mir_unit_scoped=true`), `rsf_cross_module_body_audit_allowed_v1()` intentionally fails closed to prevent emitted `.o` code from depending on uninvalidated foreign `HirFunction.body`, causing `reader` in `main.spl` calling imported `qty.bump(i)` to still emit `__simple_m6_clone_*` at entry (`O(N)` scaling).

### Fix
- Added fail-closed body-derived RSF harmlessness summary analysis in `src/compiler/20.hir/hir_lowering/module_surface_rsf_harmless_v1.spl` (registered in `src/compiler/source_inventory.lock`):
  - Computes `MODULE_SURFACE_CALLEE_RSF_HARMLESS_V1` (bit 4) and `MODULE_SURFACE_CALLEE_RSF_FRESH_RETURN_V1` (bit 8) on `ModuleSurfaceCallable` for eligible non-generic, non-extern, non-mutating functions and value-struct inherent methods, closing intra-module edges and resolving transitive cross-module dependencies in `module_surfaces_freeze` (`module_surface_registry_index.spl`).
  - Computes per-surface `rsf_summary_digest_v1` folded into `hir_cache_closure_digest` (`src/compiler/80.driver/driver_hir_cache.spl`) so flipping a private body from harmless to stateful invalidates cache while preserving existing `module-surface-semantic-v1` digests.
- Captured `rsf_harmless_*` rows in `SurfaceCalleeSummaryRowsV1` (`driver_surface_call_origin_rows_v1.spl`, `driver_hir_pipeline_lowering.spl`, `driver_pipeline_lowering.spl`) and registered them on `MirLowering` (`register_surface_rsf_harmless_rows_v1` in `returned_struct_free_structs_v1.spl`, promoted in `transient_owner.spl`) with collision poisoning.
- Consulted `surface_rsf_harmless_callees_v1` in `struct_param_harmless_callees_v1.spl` Pass A & Pass B when `not allow_xmod_bodies`, failing closed on unknown, stateful, mocked, `nogc_strict`, foreign, or colliding callees without reading any foreign `HirFunction.body`.

### Verification
- `test/01_unit/compiler/mir/struct_param_imported_callee_file_obj_spec.spl`: **3/3 PASS** (`mir_unit_scoped=true` 2-file/3-module transitive/fresh-return/method elision = 0 clones, stateful global-mutating fail-closed > 0 clones, `rsf_summary_digest_v1` stability across harmless edits and invalidation on harmlessness flip).
- `test/01_unit/compiler/mir/struct_param_imported_callee_repro_spec.spl`: **2/2 PASS**.
- `test/01_unit/compiler/mir/struct_param_imported_callee_prevention_spec.spl`: **5/5 PASS**.
- `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`: **PASS**.
- `test/01_unit/compiler/hir/module_surface_projection_digest_identity_spec.spl`: **7/7 PASS**.
