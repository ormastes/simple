# P3a names the K1 composition's symbols after its file path, not after the module it overlays

- **Date:** 2026-11-30
- **Status:** fix-implemented-verification-pending (P1); frontend/HIR overlay module-name fixes implemented (`frontend.spl`, `module_build.spl`, `module_surface_registry.spl`), `frontend_overlay_module_name_binding_spec.spl` 2/2 PASS; pending Stage-3 MIR native-build of `k1_composition_overlay_symbol_prefix_repro_spec.spl` and P3a overlay symbol verification.
- **Area:** module naming of a `src/compositions/<name>/` overlay
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…`, built from frozen `be698e8279c`

## Fix 2026-12-23 (Lane A6, `release/1.0.0 @ f26b02ef093`)

Root cause of the persistent `STAGE2_TIP --emit-object` failure (`p1vp_v3_stage2_emit_20261219`):
- `compile_targets.spl:1988` and `bootstrap_focused_native_build.spl:299` explicitly set `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE=0` before calling the driver so `driver_source_pipeline_loading.spl` enters `entry_closure_walk`; the driver flips it to `1` only at line `1468` after the walk finishes.
- Both `_driver_collect_requested_entry_source` (`driver_entry_closure_core.spl:3082`) and `_driver_collect_entry_import_source` (`driver_entry_closure_core.spl:2976`) are only called inside that closure walk, yet passed `_driver_entry_closure_mode()` (which returned `false`), skipping `driver_composition_overlay_module_name_v1` and leaving `compositions.<overlay>.*` first for `_driver_unique_physical_sources`.
- Fixed by passing `true` at both call sites in `src/compiler/80.driver/driver_entry_closure_core.spl`.
- Added regression spec `test/01_unit/compiler/driver/composition_overlay_entry_closure_aliases_spec.spl` (2/2 PASS with `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE=0`).
- Status stays `verification_pending` until a rebuilt Stage-2 binary confirms `crit_stage2_emit_object` emits canonical `plugins.backend_registry.*` and `compiler.driver.bootstrap_k1_selected.*`.

## Symptom (measured)

`src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl`
overlays the stub `src/compiler/80.driver/bootstrap_k1_selected.spl`, whose
module is `compiler.driver.bootstrap_k1_selected`. P3a's own object for the
overlay (in P3a's build cache) defines:

```
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.bootstrap_compile_context_to_native_local
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.bootstrap_compile_to_native_local
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.install_selected_k1_backend_table_v1
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.selected_k1_backend_policy_v1
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.selected_k1_backend_table_diagnostic_v1
compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.selected_k1_backend_table_v1
```

The P4 pool callers, for example `app.cli._CliMain.main_and_help`, reference
`compiler.driver.bootstrap_k1_selected.selected_k1_backend_policy_v1` and
`...install_selected_k1_backend_table_v1`. An overlay object therefore cannot
replace the stub by symbol name. The P3a build itself links, because there
its callers are compiled in the same build and reference the prefixed names.
The same happens when the overlay is reached through an importing entry
(`--source src/compositions/kernel_llvm_cranelift` first).

## Lane workaround (`@workaround`, hand link only)

`p4-lane-20261130/handlink/merge_k1.sh` copies every object it adds from the
K1 hand compile and renames these six symbols to their
`compiler.driver.bootstrap_k1_selected.*` names with `llvm-objcopy-23
--redefine-syms`. That changes symbol names only, never code. It then drops
the stub row from the hand-link `build_cache.sdn`. The original cache objects
are untouched.

## Fix

An overlay under `src/compositions/<name>/<root>/…` should take the module
name of the file it overlays, so callers bind to it by name.

Related: `build_phase3_phase4_p4_commands_bind_no_k1_composition_2026-11-30.md`.

## Verification Update (2026-12-19, `p1vp-v3`, `linux_aarch64`)

- **Verdict:** `verification_pending` (`source_sha=84a3d6579e0`).
- `SEED_TIP` (`59dced1d...`): `k1_composition_overlay_symbol_prefix_repro_spec.spl` `2/2 PASS`, `frontend_overlay_module_name_binding_spec.spl` `4/4 PASS`.
- `STAGE2_TIP` (`7c977372...`): live native reproduction still FAILS — `nm -C` on `STAGE2_TIP` retains `T compositions__kernel_llvm_cranelift__compiler__driver__bootstrap_k1_selected__*`, and `STAGE2_TIP native-build --emit-object --entry-closure --source src/compositions/cuda_disabled --entry src/compositions/cuda_disabled/plugins/backend_registry/selected_cuda_backend.spl --backend llvm` emits `T compositions.cuda_disabled.plugins.backend_registry.selected_cuda_backend.*` instead of canonical `plugins.backend_registry.*`.
- **Remaining:** Ensure `native-build` driver/module naming emits canonical overlaid module prefixes (`plugins.backend_registry.*`, `compiler.driver.bootstrap_k1_selected.*`) in emitted objects and rebuilt Stage 2/3 binaries.

## Second half 2026-12-23 (lane C, on top of PR #20026)

#20026 is needed but not enough. With it, a native build run from the driver source at `3481a3434dd` still named the selected overlay `compositions.<x>.*`:

- `_driver_physical_module_identity` accepts only files below `<cwd>/src` or `<cwd>/examples`. Native-build compiles `build/scv/snapshots/<rev>/src/...`, so the overlay rule was skipped.
- Where the rule did apply, it named every overlay M, selected or not.
- HIR stamps the source path as owner. For an overlay that path folds to `compositions.<x>.M`, so once the module is M its own globals and methods look foreign (`missing provider declaration for imported global`).

Fix: `driver_overlay_select_rows_v1` gives the name M to the one overlay that the ordered `--source` roots select; the coordinator walk and the worker loader both call it. `driver_module_owner_filename_v1` makes M the owner HIR stamps.
Specs: `composition_overlay_selection_spec.spl`, `composition_overlay_entry_closure_aliases_spec.spl`.

Since the owner of a selected overlay is M, everything keyed by the FILE asks `module_source_path_v1()`: function attributes for AOP `attr(...)`, SCV snapshot and test-importer rules, the auto-public type rule, `pri` imports. A handler of a local aspect may carry the file or the module name. If the replaced file is compiled too (a relative `use .sel` beside it), the collision message names both files and their source roots.
Spec: `composition_overlay_selected_identity_spec.spl` (attributes, equal cache keys of coordinator and worker, one counter behind both spellings, message).
Open: the same check on a self-hosted binary built from this fix.
