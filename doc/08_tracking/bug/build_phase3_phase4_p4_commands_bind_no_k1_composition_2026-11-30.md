# build-phase3-phase4.shs: the P4 commands bind no K1 composition, so the full CLI links the fail-closed K1 stub

- **Date:** 2026-11-30
- **Status:** FIXED (P0). PR #13138 (merge `08a12e572cc`) added `$STAGE3_POLICY_K1_ROOT` to `scripts/bootstrap/build-phase3-phase4.shs` (`p4_require_k1_root`, `build_p4_sources_str`, `run_p4a_debug_spy`, `run_p4b_release`, `run_stage4_backend_dynlibs`, Stage-5 tool loop, `run_p4_internal_linker_gate`). Subsequent commits `cb376c9e977` (raised focused native-build cap from 6 to 10 `--source` roots), `57beb06c433` (`focused_native_build_selects_composition` preserves composition `--source` roots on the Stage-4 capsule), and `a6d7d7489b9` (retired `bootstrap_main.spl` so `src/app/cli/main.spl` routes through `native_build_main.spl`/`compile_targets.spl` without stripping `--source` roots) resolved the post-merge audit items. Verified on `origin/release/1.0.0` (2026-12-07): `build-phase3-phase4.shs --selftest` (14 groups incl. 2g/4d), `fast-verify-bootstrap-scripts.shs` (9/9), `p4_k1_composition_precedence_spec.spl` (2/2, confirming 8-root P4 K1 and `cuda_disabled` overlay precedence over base `src/compiler` and `src/plugins`), `bootstrap_focused_native_build_spec.spl` (11/11), `source_root_composition_precedence_spec.spl` (13/13), `source_root_doubled_package_import_spec.spl` (7/7), and `composition_overlay_module_name_spec.spl` (2/2).
- **Area:** bootstrap wrapper, P4 (full CLI) native-build commands
- **Blocks:** any P4 that `build-phase3-phase4.shs` builds. That includes the
  planned sanctioned dynload P4 run (`--phase=p4 --p4-link-mode=dynload`).

## Symptom (measured, P4 lane, frozen tree `be698e8279c`)

The full CLI was hand-linked from the P4 pool objects, with
`-Wl,--allow-shlib-undefined` added for a **diagnostic probe only**. Every
command, `--version` included, then exits 1 with:

```
PLUG-E-K1-POLICY: binary composition does not match requested policy
```

The check is `cli_main_with_execution_mode` in
`src/app/cli/_CliMain/main_and_help.spl`. It accepts only the K1 policy
`llvm-cranelift` or `llvm`.

## Cause

Measured from the P4 build cache:

- `build_cache.sdn` has exactly one row for the module
  `compiler.driver.bootstrap_k1_selected`. It is the fail-closed stub
  `src/compiler/80.driver/bootstrap_k1_selected.spl`, whose
  `selected_k1_backend_policy_v1()` returns `"unselected"`.
- There are **zero** rows under `src/compositions/`. None of the K1 port
  modules has a row: `static_backend_{cranelift,interpreter,llvm}_port`,
  `static_backend_cranelift_jit_lane`, `driver.driver_bootstrap`.
- P3a itself was built with
  `src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl`.
  That file is in its own cache, and its P3 command passes `--source
  "$STAGE3_POLICY_K1_ROOT"` first (frozen lane copy of the wrapper, line 593).

The wrapper on `release/1.0.0` (`17b53296691`) passes `--source
src/compositions/cuda_disabled` (plus `backends_host_only` when present),
`src/compiler`, `src/app`, `src/lib` and `src/os`. It passes **no**
`kernel_llvm*` root in these places:

- `scripts/bootstrap/build-phase3-phase4.shs:1231-1261`: P4 debug+xray (`P4-cli-debug-xray`);
- `:1365-1391`: P4 release (`P4-cli-release`);
- `:1439-1450`: the P4 tool loop (`P4-$t_name`);
- `:742-744`: `_bps_out`, the dry-run source list echoed as `CMD_P4_*` at `:804` and `:819`.

The file contains no `K1` or `k1` token at all.

The other P4 producers do bind it:

- `scripts/bootstrap/bootstrap-from-scratch.sh:2389-2412` (`k1_composition_root`);
- `scripts/bootstrap/build-phase4-direct-product.shs:375,451`;
- `scripts/bootstrap/bootstrap-phase4-grouped.shs:384`.

All three pass `src/compositions/kernel_llvm_cranelift`.

## Second observation (measured; mechanism not confirmed)

Overlays did not win even where they were passed. In the same P4 cache,
`src/compositions/cuda_disabled/plugins/backend_registry/selected_cuda_backend.spl`
was passed with `--source`, yet the **base**
`src/plugins/backend_registry/selected_cuda_backend.spl` is the compiled row.
The frozen wrapper also passes `--source src/plugins`. So adding the K1 root to
the P4 commands may not be enough on this route. A build that adds it must
also confirm that the composition row, not the base row, is compiled.

## Lane workaround

Hand tree only, recorded in the status doc. P3a compiles the
`kernel_llvm_cranelift` K1 module and its ports in the same source-root order
as the P3 command. The stub row is then replaced in the hand-link
`build_cache.sdn`.
