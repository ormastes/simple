# Wave M Lane 2 Evidence: Multi-Module `file->obj` Worker Boundary Surface Return Propagation

- **Lane / Branch:** `rel100-wM-lane2` (`work/rel100-wM-lane2-file-obj-surface-returns`)
- **Base commit:** `b4d43664c4` (`origin/release/1.0.0`)
- **Admitted Stage-2 Binary Used for Live Reproduction:** `S2_WI` (`source_sha=6082bb045e`, `linux_x86_64`, `--backend llvm`)
- **Unit Spec Runner:** Rust seed (`/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple --mode=interpreter`)
- **Bug Status:** Both bugs honestly remain `status=verification_pending` (pure-Simple compiler fix; live multi-module `file->obj` Stage-2 verification requires a Stage-2 LLVM binary built after this PR lands).

---

## Live Stage-2 Reproduction of Wave DEF Phase 2 Failures

On the admitted Stage-2 binary (`6082bb045e`), all three Wave DEF Phase 2 multi-module `file->obj` worker failures reproduced **character-for-character** when a cold worker parsed dependency surfaces through `module_surface_skeleton_v1` (`SIMPLE_FRONTEND_CACHE=0`, and `SIMPLE_UNIT_TLDR_IMPORTS=0` for `B12_PREV`):

1. **`B07_EXACT_MULTI_REPRO`** (`native_function_value_forms_refused_2026-12-31`):
   - Printed `void 2.5` / `() 3.0 4.0` instead of `void 2.5` / `10.5 3.0 4.0`, and emitted false-positive `[W-UNIT-VALUE-USED] a string interpolation uses the value of fv` (`count=1`).
2. **`B07_EXACT_MULTI_PREV`** (`native_function_value_forms_refused_2026-12-31`):
   - Aborted MIR lowering with:
     `MIR lowering error: indirect callable lacks a proven function signature at .../fnval_prev_main.spl:12:29` (`val f_pick = if true: f_helper else: Ops.halve`) plus false-positive `W-UNIT-VALUE-USED` on `f_helper`.
3. **`B12_PREV`** (`native_importer_takes_value_of_function_without_result_2026-12-31`):
   - Printed `() () () () ()` instead of `() () 5 7 60` and emitted `W-UNIT-VALUE-USED count=5` (3 false positives on `Buf.read()`, `Buf.give(2)`, `Buf.tail_call(6)`).

---

## Root Cause

1. **Primary Root Cause (`src/compiler/80.driver/cache/module_surface_skeleton_v1.spl`):**
   - `module_surface_skeleton_v1` blanked every non-generic, non-`@inline`, non-`const fn`, non-`async fn` body to a single `pass_do_nothing` line **without checking whether the function/method header stated an explicit `-> T` return type**.
   - In `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:1509`, `EXPR_PASS_DO_NOTHING` lowers to `ExprKind.TupleLit([])` (`()`).
   - When `module_surface_from_owner` (`src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`) extracted `ModuleSurfaceCallable` from a skeleton-parsed dependency module:
     - `_surface_callable_is_provably_unit_v1` saw `ExprKind.TupleLit([])` and returned **`true`** (`inferred_unit_return_v1 = true`) for **every** untyped function and method (`k_val`, `helper_ret`, `Buf.read`, `Buf.give`, `Buf.tail_call`)!
     - `_surface_infer_callable_simple_return_name_v1`, `_surface_infer_callable_tuple_return_v1`, and `_surface_tail_ref_v1` simultaneously saw `TupleLit([])` and lost `f64` / `private_scale(n)` / tuple return facts.
     - Consequently:
       - `k_val` became `fn(f64) -> Unit` (`fv(3.5)` printed `()`).
       - `helper_ret` became `fn(f64) -> Unit`, disagreeing with `Ops.halve: fn(f64) -> f64` in `if true: f_helper else: Ops.halve` (`mir_stmts_hir_types_agree` returned `false`, leaving `f_pick` without a proven function signature).
       - `Buf.read()`, `Buf.give(2)`, and `Buf.tail_call(6)` became `Unit` (printing `() () () () ()` with 3 false-positive `W-UNIT-VALUE-USED` warnings).
   - Note: In warm single-worker runs after `458ee002c1` (which fixed the separate invalid `StmtKind.Pass` pattern in `_surface_callable_is_provably_unit_v1`), `driver_source_parse_selected.spl` bypassed `worker_surface_text_v1` whenever `_warm_full_source_frontend_cache_present_v1` hit, masking the skeleton bug until cold cache / multi-worker / `.surface` sidecar / `SIMPLE_FRONTEND_CACHE=0` / `SIMPLE_UNIT_TLDR_IMPORTS=0` runs hit `module_surface_skeleton_v1`.
2. **Stale Skeleton Cache Invalidation (`driver_worker_surface_closure_v1.spl`, `module_artifacts_v1.spl`):**
   - Cached `.surface` sidecars (`simple-worker-surface v3`) and `.tldr` companions (`simple-tldr-companion: 8`) store `module_surface_skeleton_v1` output verbatim. Without bumping both headers, pre-fix cached skeletons with blanked untyped bodies would continue poisoning builds.
3. **Body-Free Declaration Repository Parity (`declaration_providers_v1.spl`, `module_lowering.spl`):**
   - `MirLowering.register_imported_untyped_callable_returns_v1` only scanned `providers: [HirModule]`. When body-free `MirHirDeclarationRepositoryV1` (`self.declaration_repository != None`) replaces full provider `HirModule`s, imported untyped callable return types from `MirHirModuleDeclarationsV1.functions` were not populated into `self.fn_return_types`.

---

## Fixes Applied

- **`src/compiler/80.driver/cache/module_surface_skeleton_v1.spl`**:
  - Added `_skel_params_end_v1` and `_skel_header_states_return_v1` (handling nested `()`, callback parameter types like `cb: fn() -> i64`, string-quoted defaults, multi-line headers, and stripped `#` comments).
  - Kept bodies verbatim whenever `not _skel_header_states_return_v1(header)` while continuing to blank explicitly typed `-> T` bodies to `pass_do_nothing`.
- **`src/compiler/80.driver/driver_worker_surface_closure_v1.spl`**:
  - Bumped `WORKER_SURFACE_SIDECAR_HEADER_V1` from `"simple-worker-surface v3"` to `"simple-worker-surface v4"`.
- **`src/compiler/80.driver/cache/module_artifacts_v1.spl`**:
  - Bumped `MODULE_TLDR_COMPANION_HEADER_V1` from `"simple-tldr-companion: 8"` to `"simple-tldr-companion: 9"`.
- **`src/compiler/50.mir/_MirLowering/declaration_providers_v1.spl`** & **`src/compiler/50.mir/_MirLowering/module_lowering.spl`**:
  - Added `MirLowering.register_declaration_provider_untyped_callable_returns_v1(module: HirModule)` and wired it in `module_lowering.spl` when `self.declaration_repository != None`.
- **Carbon Packs (`config/build/carbon_lib_packs.sdn`)**:
  - Bumped `compiler_mir` `2.313.0` -> `2.314.0` (`abi_minor: 314`) and `compiler_driver` `1.161.0` -> `1.162.0` (`abi_minor: 162`).

---

## Verification Results

### New Discriminating `file->obj` Worker-Boundary Specs (FAIL Before Fix -> PASS After Fix)
| Spec | Pre-Fix | Post-Fix |
|---|---|---|
| `test/01_unit/compiler/mir/file_obj_imported_fnval_interface_repro_spec.spl` | **0/2 PASS (2 FAIL)** | **2/2 PASS** |
| `test/01_unit/compiler/hir/file_obj_imported_void_interface_prevention_spec.spl` | **0/2 PASS (2 FAIL)** | **2/2 PASS** |

### Existing Skeleton, Surface & HIR/MIR Regression Specs
- `test/01_unit/compiler/80.driver/module_surface_skeleton_scanner_spec.spl`: **21/21 PASS**
- `test/01_unit/compiler/80.driver/hir_worker_closure_digest_parity_spec.spl`: **14/14 PASS**
- `test/01_unit/compiler/driver/module_artifacts_v1_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/driver/summary_callback_split_triple_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/driver/module_surface_skeleton_multibyte_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/driver/driver_hir_worker_surface_v1_spec.spl`: **10/10 PASS**
- `test/01_unit/compiler/driver/worker_surface_differential_spec.spl`: **4/4 PASS** on all skeleton/sidecar examples (`simple-worker-surface v4` verified; 1 unrelated pre-existing `{value}` string-interp failure on line 96 under Rust seed).
- `test/01_unit/compiler/mir/native_function_value_forms_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/native_function_value_forms_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_importer_void_method_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_importer_void_method_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl`: **21/21 PASS**
- `test/01_unit/compiler/50.mir/unit_function_value_use_imported_spec.spl`: **12/12 PASS**
- `test/01_unit/compiler/mir/w10d_module_fn_value_direct_call_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/50.mir/importer_untyped_value_spec.spl`: **5/5 PASS**

---

## Remaining Blocker for Final Closure
Both `native_function_value_forms_refused_2026-12-31` and `native_importer_takes_value_of_function_without_result_2026-12-31` remain honestly in `status=verification_pending` (`blk_wm_lane2_stage2_rebuild`) until a Stage-2 LLVM binary built after this PR lands passes `B07_EXACT_MULTI_REPRO`, `B07_EXACT_MULTI_PREV`, `B12_REPRO`, and `B12_PREV` live under both warm cache and cold skeleton (`SIMPLE_FRONTEND_CACHE=0` / `SIMPLE_UNIT_TLDR_IMPORTS=0`) `file->obj` builds.
