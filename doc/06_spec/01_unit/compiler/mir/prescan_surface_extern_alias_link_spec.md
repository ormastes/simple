# Prescan and Surface Extern Alias Link-Name Propagation (`TODO 1138` Part a)

**Source Spec:** [prescan_surface_extern_alias_link_spec.spl](../../../../../../test/01_unit/compiler/mir/prescan_surface_extern_alias_link_spec.spl)
**Covers:** `src/compiler/20.hir/hir_codec.spl`, `src/compiler/20.hir/hir_lowering/module_surface_types.spl`, `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`, `src/compiler/50.mir/_MirLowering/provider_metadata.spl`, `src/compiler/80.driver/driver_surface_call_origin_rows_v1.spl`, `src/compiler/80.driver/driver_pipeline_lowering.spl`

## Overview

Ensures body-less `@extern("runtime", "rt_x")` aliases keep their target link symbol `rt_x` across both the HIR-scalar MIR prescan bridge (`hir_fn_scalars_with_keys_in_v1` -> `prescan_one_function_v1`) and the PM3 TLDR surface origin transport (`SurfaceCallOriginRowsV1` -> `register_surface_callable_origin_rows_v1`).

## Scenarios

1. **Closure-Module Scalar Prescan:** Verifies `hir_fn_scalars_with_keys_in_v1` + `prescan_one_function_v1` registers `"rt_getpid"` for `@extern("runtime", "rt_getpid") pub fn pid_alias()` while preserving plain `extern fn rt_direct_plain()`.
2. **Surface/TLDR Call-Origin Lane:** Verifies `surface_call_origin_rows_capture_v1` + `register_surface_callable_origin_rows_v1` populates `callable_link_names` with `"rt_getpid"` without HIR residency.
