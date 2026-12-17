# Bug: `ModuleSurfacesByName.empty()` Orphan Static Impl Under Selective Module Loading

- **Date:** 2026-12-17
- **Status:** Fixed
- **Branches:** `release/1.0.0`, `main`

## Root Cause

`class ModuleSurfacesByName` is defined in `src/compiler/20.hir/hir_lowering/module_surface_types.spl`, while its `impl ModuleSurfacesByName:` block—including `static fn empty() -> ModuleSurfacesByName:`—was defined in a separate module, `src/compiler/20.hir/hir_lowering/module_surface_registry.spl`.

Under selective module loading, callers such as `src/compiler/20.hir/hir_lowering/types.spl` that import `ModuleSurfacesByName` and `hirlowering_for_module` without pulling in `module_surface_registry.spl` never load the orphan `impl ModuleSurfacesByName:` block. As a result, `ModuleSurfacesByName.empty()` fails HIR lowering with:

`unresolved method call: empty (receiver kind function) at src/compiler/20.hir/hir_lowering/types.spl`

## Fix

1. Moved `static fn empty() -> ModuleSurfacesByName:` directly inside `class ModuleSurfacesByName:` in `src/compiler/20.hir/hir_lowering/module_surface_types.spl`.
2. Removed the duplicate `static fn empty()` from `impl ModuleSurfacesByName:` in `src/compiler/20.hir/hir_lowering/module_surface_registry.spl`, retaining `static fn from_parts(...)`.
3. Left `struct ModuleSurfaceBuilder:` untouched as a `struct`.

## Verification (`release/1.0.0` worktree)

- `SIMPLE_LIB=/private/tmp/wt-w2a-hir-empty-rel/src /Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple run test/01_unit/compiler/hir/explicit_import_beats_package_sibling_spec.spl`
  - **Exit:** `0`
  - **Output:** `Results: 1 total, 1 passed, 0 failed` (`explicit named import beats package sibling / it preserves explicit imported callable and constant owner while binding unbound sibling items ... ok`)
- `SIMPLE_LIB=/private/tmp/wt-w2a-hir-empty-rel/src /Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple run test/02_integration/compiler/streaming_surface_builder_reference_stress_probe.spl`
  - **Exit:** `1` (`streaming_surface_builder_single_frame_stress=FAIL reason=production-boundary-not-single-frame`)
  - **Note:** Pre-existing on `origin/release/1.0.0` and unrelated to this fix: the probe checks `file_read("src/compiler/20.hir/hir_lowering/module_surface.spl")` for `"struct ModuleSurfaceBuilder:"`, whereas `module_surface.spl` was already split into a 7-line re-export facade in an earlier refactor and `struct ModuleSurfaceBuilder:` lives in `module_surface_types.spl`.
- `sh scripts/audit/direct-env-runtime-guard.shs --working`
  - **Exit:** `0` (`STATUS: PASS direct-env-runtime-guard`)
