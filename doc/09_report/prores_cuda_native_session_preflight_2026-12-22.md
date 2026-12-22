# ProRes CUDA native session preflight stall

On the GB10 AArch64 host, the Simple AOT probe built successfully, then consumed one CPU for over two minutes without returning a receipt. A separate debugger replay sampled the OOM-injection check in the context creation path. The sampled stack alone does not identify the root cause or establish a deadlock.

## Replay

From this branch set COMPILER to an admitted native Simple compiler and PROVIDER to the CUDA-enabled libsimple_runtime.so. The original compiler was the stage2-admitted binary in the cold-start bootstrap tree. The original CUDA driver was 580.173.02. The checked-in probe supplies 65,537 signed inputs and expects a native receipt with a device identity and the result of a scalar comparison.

```sh
"$COMPILER" native-build --source src/lib --source src/app --entry-closure \
  --entry src/app/test/prores_weighted_dc_cuda_probe.spl --output /tmp/prores-weighted-dc-aot
export SIMPLE_CUDA_PROVIDER_PATH="$PROVIDER"
SIMPLE_CUDA_PROVIDER_SHA256=$(sha256sum "$PROVIDER" | cut -d' ' -f1)
export SIMPLE_CUDA_PROVIDER_SHA256
timeout 150 /tmp/prores-weighted-dc-aot
```

Expected result is exit zero with CUDA_DC_MATCH. The observed run remained silent until manually terminated. A second invocation under GDB, interrupted after five seconds, sampled the following frames in leaf-to-caller order.

```
rt_core_immortal_hash64
core_immortal_table_has_ptr
rt_core_is_registered_immortal_ptr
rt_core_is_registered_enum
rt_core_as_enum
rt_enum_check_variant
lib.nogc_sync_mut.sffi.dynamic.DynLib.load_checked
lib.nogc_sync_mut.sffi.dynamic.DynLib.load
lib.gc_async_mut.gpu.engine2d.cuda_session._cuda_ctx_take_injected_oom
lib.gc_async_mut.gpu.engine2d.cuda_session._cuda_ctx_create_raw
```

The source hook uses a sequentially consistent atomic load and compare-exchange loop. Investigate the native lowering and the loaded atomic implementation before changing the hook. This run provides no receipt for GPU submission, completion or readback.

## Unresolved context ownership

The candidate selects quarantined shutdown before attempting confirmed retirement. On ordinary retirement failure it returns an unconfirmed status without calling shutdown a second time. The Boolean retirement interface does not distinguish a rejected attempt from an attempted destroy with uncertain outcome. The quarantine shutdown interface clears local owner state without returning a destroy receipt. The current batch API returns neither an owner ticket nor a terminal teardown receipt on those error paths. A provider-owned quarantine registry or equivalent lifetime guarantee is needed before promotion. The two error strings do not establish cleanup.
