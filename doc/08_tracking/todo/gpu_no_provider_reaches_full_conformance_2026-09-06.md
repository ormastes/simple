# TODO: [gpu][P2] Promote a provider from routing_only to full once fences and phases exist

Date: 2026-09-06
Lane: GPU scheduler hardening (plan doc/03_plan/ui/gpu_scheduler_hardening_gpu_resident_rendering.md)
Rule: this may not be closed by a source scan, a routing receipt, or an interpreter run.

No provider grades `full` today, so every receipt in the tree is `routing_evidence_only`
and autonomous submission stays refused. The per-provider seams are marked in
`src/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes.spl`. A provider also cannot grade
full without device timestamps, since it could never supply qualifying evidence.

Closing evidence: a provider reporting `fence_token_available=true`, `distinct_phases=true`
and `device_timestamps_available=true` backed by real externs, a conformance report graded
`full`, and an epoch whose `device_execution_proven` flips true on qualifying evidence.

## 2026-12-09 — Vulkan Promoted to `full` on Linux `aarch64` NVIDIA GB10

1. `src/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes.spl` now queries `vulkan_sffi_async_session_supported() > 0 and vulkan_sffi_fence_submission_supported()`, `vulkan_sffi_fence_submission_supported()`, and `vulkan_sffi_timestamp_queries_supported()` (`spl_vk_*` backed by `VkQueryPool`).
2. `SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes_spec.spl --mode=interpreter` (6/6 PASS) and `SIMPLE_JIT_SPEC_ENTRY=1 ...` (6/6 PASS) verify Vulkan reaches `grade=full` (`missing_for_full=""`), while Metal and DirectX stay non-full with named gaps.
3. Live compiled JIT execution (`SIMPLE_GPU_TEST=1 SIMPLE_BINARY_IDENTITY="simple-gb10-jit" SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_LIB=src bin/local/simple test test/03_system/app/ui.browser/feature/gpu_resident_vulkan_slice_spec.spl`, 2/2 PASS) flipped `qualifies=true` and `proven=true` on `NVIDIA GB10`:

```
ts_avail=true;ts_begin=1467338880860288;ts_end=1467339018776544;device=NVIDIA GB10;qualifies=true;profile=gpu_scene_static_pool;phase=gpu_finished;terminal=false;reason=0;missing=0;semantic=none;data=none;autonomy=none;assurance=none;proven=true
```

## 2026-12-09 Apple M4 Native Verification

- Metal (`build/sffi/libspl_metal.dylib`, SHA-256 `07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`) now reaches `grade=full` on Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`) in `./tmp/w3_metal_native_verify` (SHA-256 `4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`):
  `[1] probe available=true device=Apple M4 type=metal3 id=4294968225 phases=true fence=true ts=true grade=full` (`FAILURES=0`).
- `gpu_provider_probes_spec.spl`: `6/6 ok` in direct interpret mode (`EXIT=0`). DirectX seams remain marked with their existing TODOs.
