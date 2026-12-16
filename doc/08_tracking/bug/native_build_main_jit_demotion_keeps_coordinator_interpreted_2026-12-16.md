# native-build coordinator and worker drop to the interpreter on the seed: the coordinator stays ~2.6 GB resident for a one-module build

**Severity:** P1 (root of the 5.1-6.0 GB tree peak of a one-module native-build under the 6 GB cap; blocks the seed redeploy margin)
**Status:** open
**Found by:** seed native-build P1 lane, 2026-12-16
**Related:** `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15` (the "still open" finding), `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`

## Observed

`seed native-build --entry-closure` of the 70-line site-J fixture (seed
d761b50, sha256 `721b345807b9517d`, release/1.0.0 `d761b50e50d`) prints, for the
coordinator module and the worker module:

```
[jit-fallback] HIR lowering error: Unsupported feature: cannot infer field type while lowering
  compile_portable_text_fragment_v1: struct 'ANY' field 'message' [in src/app/cli/native_build_main.spl]:
  whole module dropped to the interpreter
[jit-fallback] HIR lowering error: Cannot infer field type: struct 'ResultTypeMapping' field 'ok_c_type'
  [in src/app/cli/native_build_worker.spl]: whole module dropped to the interpreter
```

Older seeds (`seed_efa9a1bacafe`, `seed_rel16705`) additionally report
E-OPTION-ARG presence-guard errors in `native_build_main.spl`
(`compile_source_inventory_publish_read_base_v1` arg 3,
`scv_compile_snapshot_acquire_layout_cost_v1` arg 4,
`_mir_hir_project_verified_module_in_owned_scope_v1` arg 6) and in
`native_build_worker.spl` (`translate_call_indirect` arg 5); seed d761b50 no
longer prints those, but the module is still demoted by the field-type
inference failure above.

## Cost

The interpreted coordinator holds ~2.6 GB (largest process 2,660,112-2,800,196
kB) for the whole build while its `native_build_worker.spl` child (also
interpreted, ~2.6 GB) compiles: tree RSS 5,139,132-5,207,408 kB for one module,
5.2-6.0 GB cgroup peak, against a 6 GB cap.

## Next steps

1. Find the `ANY`-typed receiver in `compile_portable_text_fragment_v1` and the
   `ResultTypeMapping.ok_c_type` field the seed HIR cannot type; fix the source
   or the seed lowering so both modules JIT.
2. Re-measure the coordinator RSS once the module JITs; confirm with
   `SIMPLE_JIT_STRICT=1` that no module demotes.
