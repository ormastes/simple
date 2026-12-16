# native-build coordinator and worker drop to the interpreter on the seed: the coordinator stays ~2.6 GB resident for a one-module build

**Severity:** P1 (JIT demotion fixed; 6 GB RSS follow-up also fixed and verified on deployed seed `380c1296513`)
**Status:** CLOSED (fixed; verified on deployed seed `380c1296513` — `native_build_main.spl --help` and `native_build_worker.spl --help` under `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1` report `0` `[jit-fallback]`; direct Site-J `SIMPLE_JIT_STRICT=1 native-build` passes under `MemoryMax=6G` at `1:47.19`, `5.20 GiB`)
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

## Root Cause & Fix (2026-12-16)

Two root causes caused JIT demotion on `native_build_main.spl` and `native_build_worker.spl`:

1. **Rust seed module resolution shadowing (`src/compiler_rust/compiler/src/pipeline/module_loader.rs`):**
   - `resolve_numbered_parts_from_root` could match a nested subdirectory under `80.driver/backend/` ahead of the numbered layer `70.backend/` depending on directory traversal order.
   - Fixed by sorting `cached_read_dir` entries by name (`entries.sort_by(|a, b| a.0.cmp(&b.0))`) and preferring direct numbered layer matches (`suffix == part` under a 1-3 ASCII digit prefix) over nested child directories (`path.join(part)`), with unit test `resolve_numbered_parts_prefers_numbered_layer_over_nested_subdir` (`cargo test -p simple-compiler module_loader`: 127 passed, 0 failed, 1 ignored).
2. **Simple HIR type-annotation, closure-ABI, and visibility gaps (15 `.spl` files):**
   - `src/compiler/80.driver/driver_aot_codegen_outputs.spl`: imported `CompileError` and `GpuBackendKernelPlan`; typed `val err: CompileError = error` and `val plan: GpuBackendKernelPlan = ...`.
   - `src/compiler/70.backend/backend/error_conversion.spl`, `src/compiler/90.tools/header_gen/c_header.spl`, `src/plugins/backend_c/_CBackendTranslate/export_wrappers.spl`: made `ResultTypeMapping` `pub`, imported it, and typed `val mapping: ResultTypeMapping = map_result_type(type_name)`.
   - `src/compiler/70.backend/backend/gpu_backend_metadata.spl`, `src/compiler/70.backend/backend/opencl_backend.spl`, `src/plugins/backend_opencl/opencl_backend.spl`: made `GpuBackendKernelPlan` `pub` and typed `val plan: GpuBackendKernelPlan = OpenClBackend.plan_module_kernels(module)`.
   - `src/plugins/backend_vhdl/driver/driver_aot_vhdl_output.spl`, `src/plugins/backend_vhdl/provider_entry.spl`, `src/compiler/80.driver/driver_riscv_gen2_product.spl`: imported `HwirStrictVhdlResult` and typed `strict` / `emitted: HwirStrictVhdlResult`.
   - `src/compiler/70.backend/backend/llvm_cross_target.spl`, `src/compiler/80.driver/watcher/smf_manifest.spl`: made `TargetToolchain` `pub`, imported it, and typed `val tc: TargetToolchain = toolchain_for_host(host_os(), host_arch())`.
   - `src/compiler/80.driver/driver_build/group_native_compile_pairs.spl`: imported and annotated `GroupNativeLlvmPairResultV1` and `GroupNativeThreadCapabilityV1`.
   - `src/compiler/80.driver/driver_build/native_codegen_pool_v1.spl`: typed `val typed_cap_probe: fn(i64) -> i64 = cap_probe` in `native_codegen_pool_run_v1`.
   - `src/compiler/80.driver/driver_build/native_link_receipt_v1.spl`: added local wrappers `_native_link_with_receipt_runner_v1` and `_native_shared_link_runner_v1`.
   - `src/lib/nogc_sync_mut/io/process_ops.spl`: marked 9 `_process_*_raw` helpers `pub fn`.
   - `src/compiler/70.backend/backend/runtime_compiler.spl`: marked `pub fn cleanup_runtime_objects(objects: [text]):`.

## Verification (rebuilt bootstrap seed)

- `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1` on `src/app/cli/native_build_main.spl --help`: exit 0, ZERO `[jit-fallback]`.
- `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1` on `src/app/cli/native_build_worker.spl --help`: exit 0 (expected `error: native_build_worker.spl is an internal entrypoint`), ZERO `[jit-fallback]`.
- Lightweight 1-module `native-build --entry-closure` (`SIMPLE_JIT_STRICT=1`):
  - Under `systemd-run --user --scope -p MemoryMax=6G`: coordinator JIT-compiled ~5,400 functions + `70.backend` (`4,221,540 KiB` coordinator peak), spawned worker, and hit cgroup `oom-kill`.
  - Under `systemd-run --user --scope -p MemoryMax=12G`: succeeded in `96.82 s`, max RSS `8,142,736 KiB` (coordinator peak `4,153,752 KiB`, worker `[mir] 1/1 rss_mib=6077`, `[codegen] 1/1 rss_mib=6085`), output binary printed `ok`.
- `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl`: OOM-killed under both `MemoryMax=6G` and `MemoryMax=12G` because outer `simple test` + test runner + JIT-compiled coordinator + JIT-compiled worker exceed 12 GiB combined.

## Next steps

1. Reduce JIT coordinator + worker memory footprint (e.g., avoid JIT-compiling full `70.backend` in the coordinator process or shrink per-process closure) so a 1-module `native-build` fits inside the 6 GB cgroup cap and `struct_param_mut_sibling_entry_copy_spec.spl` completes without OOM.
