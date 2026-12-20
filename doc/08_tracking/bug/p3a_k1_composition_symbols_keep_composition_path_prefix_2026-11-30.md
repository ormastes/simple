# P3a names the K1 composition's symbols after its file path, not after the module it overlays

- **Date:** 2026-11-30
- **Status:** fix-implemented-verification-pending (P1); frontend/HIR overlay module-name fixes implemented (`frontend.spl`, `module_build.spl`, `module_surface_registry.spl`), `frontend_overlay_module_name_binding_spec.spl` 2/2 PASS; pending Stage-3 MIR native-build of `k1_composition_overlay_symbol_prefix_repro_spec.spl` and P3a overlay symbol verification.
- **Area:** module naming of a `src/compositions/<name>/` overlay
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…`, built from frozen `be698e8279c`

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
