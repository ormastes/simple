# TODO: [gpu][P2] Exercise the Metal provider probe on a host where metal_available() is true

Date: 2026-09-06
Lane: GPU scheduler hardening (plan doc/03_plan/ui/gpu_scheduler_hardening_gpu_resident_rendering.md)
Rule: this may not be closed by a source scan, a routing receipt, or an interpreter run.

Under the current seed the Metal probe reports unavailable (`rt_metal_is_available`
returns false) even on this Apple M4, while the same device answers through the
Vulkan/MoltenVK lane. The probe's available branch is therefore never executed here.

Closing evidence: a probe transcript from a host where `metal_available()` is true, showing a
non-empty device name and driver identity, and the conformance grade it produces.

## 2026-09-17 — probe exercised on the Apple M4 host (still open)

The probe was really executed on this Apple M4 host (not a source scan) via the seed
binary `bin/simple` (v1.0.1-beta.1 Mach-O seed, `SIMPLE_LIB=src`). Plain `test` and
`run` both work on this seed — no segfault, no `--mode=interpreter` fallback needed.

Commands run (worktree `build/mac-todo`, branch
`docs/macos-gpu-metal-probe-evidence-20260917`):

```
SIMPLE_LIB=src ./bin/simple test test/01_unit/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes_spec.spl
# -> 6 examples, 0 failures; SPEC FILE VERDICT outcome=OK; PASS (exit 0)

SIMPLE_GPU_TEST=1 SIMPLE_LIB=src ./bin/simple test test/03_system/app/ui.browser/feature/gpu_provider_conformance_device_spec.spl
# -> 2 examples, 0 failures, 2 skipped (Metal and DirectX gated scenarios skip cleanly);
#    Vulkan gated scenario passes; PASS (exit 0)

SIMPLE_LIB=src ./bin/simple run /tmp/metal_probe_driver.spl   # transcript driver, exit 0
```

Probe transcript (verbatim from the driver; Vulkan included because it reports the
same physical device the Metal branch would see):

```
provider=vulkan
api_level=vulkan-1.x
available=true
device_name=Apple M4
device_type=integrated
driver_identity=Apple M4|vendor=0000106b|device=1a040209|driver=000028a1|api=0040014e
distinct_phases=false
fence_token_available=false
device_timestamps_available=false
probe_error=
grade=routing_only
---
provider=metal
api_level=metal
available=false
device_name=
device_type=
driver_identity=
distinct_phases=false
fence_token_available=false
device_timestamps_available=false
probe_error=metal runtime not available on this host
grade=unavailable
---
provider=directx
api_level=d3d11-dxvk
available=false
device_name=
device_type=
driver_identity=
distinct_phases=false
fence_token_available=false
device_timestamps_available=false
probe_error=no D3D11/DXVK provider on macos
grade=unavailable
```

`metal_available()` is still false on the very host that owns the GPU, so per the
closing rule this row stays OPEN: no non-empty Metal device name or driver identity
was produced, and the available branch of `engine2d_gpu_probe_metal()` remains
unexercised. The Vulkan lane confirms the hardware is present and probed on this
machine (`device_name=Apple M4`, `driver_identity=...driver=000028a1...`).

Root cause is seed-side, not host hardware: the seed's Rust runtime has a real
`metal_impl` (calls `MTLCreateSystemDefaultDevice`) behind
`cfg(all(target_os = "macos", feature = "metal"))` in
`src/compiler_rust/runtime/src/metal_graphics_runtime.rs:929`, but the bootstrap seed
build compiles `simple-runtime` with only `--features runtime-symbol-table`
(`scripts/bootstrap/bootstrap-from-scratch.sh:2453`) — no `metal`. In the deployed
seed Mach-O, `rt_metal_init`, `rt_metal_is_available`, and `rt_metal_device_count`
all resolve to a single shared stub address (`nm bin/simple` → `00000001007bab9c`),
so every `rt_metal_*` probe answers 0. The portable C runtime is no better:
`rt_metal_is_available()` is a hardcoded 0 stub
(`src/runtime/runtime_core_host_services.c:94`, "The portable core capsule has no
Objective-C Metal provider"), and no Objective-C Metal provider exists anywhere in
`src/runtime/`. The dependent seams named by sibling rows stay extern-gated exactly
as written: no `addCompletedHandler`-backed phase extern, no
`rt_metal_command_buffer_event` / shared-event fence extern, no
`MTLCounterSampleBuffer` timestamp extern exists in this tree.

Unblock paths, either:
1. rebuild the macOS seed with the already-present `metal` cargo feature
   (`simple-runtime --features runtime-symbol-table,metal`) so `metal_impl` links,
   then re-run this transcript on any Apple-Silicon Mac; or
2. write an Objective-C Metal provider for the C runtime (new `src/runtime/*.m`,
   real `MTLCreateSystemDefaultDevice`) and run the transcript through a
   native-built binary.

Attribution: mac-todo lane, 2026-09-17, host Apple M4 (the only host that can
exercise this probe). Same shape as the DirectX precedent in PR #1037
(`doc/08_tracking/todo/gpu_directx_provider_probe_never_exercised_2026-09-06.md`):
row stays open with transcript + root cause recorded.

## 2026-12-09 Apple M4 Native Verification (TODOs 173, 316, 292-296)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`, load `6.68 7.85 9.03`).
- **Artifacts:** `build/sffi/libspl_metal.dylib` (SHA-256 `07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), native probe `tmp/w3_metal_native_verify` (SHA-256 `4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **Live probe result (`./tmp/w3_metal_native_verify`):**
  - `[1] probe available=true device=Apple M4 type=metal3 id=4294968225 phases=true fence=true ts=true grade=full`
  - `[1b] shared_event sig=true wait_ev=true val=42 phases sub=1 done=7 ret=15` (`addCompletedHandler` + `MTLSharedEvent`)
  - `[1c] timed_compute ok=true phases=15 t0=838188097057458 t1=838188097064083 delta=6625 gpu_start_ns=838188097057416 gpu_end_ns=838188097064041 v0=1 v63=631` (`MTLCounterSampleBuffer` / GPU timestamps)
  - `FAILURES=0` across 3 runs.
- **Interpreter check:** `test/01_unit/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes_spec.spl` `6/6 ok` (`EXIT=0`, `SIMPLE_EXECUTION_MODE=interpret`; `simple_test_runner` hit bounded 512 KiB stderr capture truncation from `[WARN] [E-MC-REP-001]`).
- **Disposition:** TODOs `173, 316, 293, 294, 295, 296` resolved on Apple M4 via dynamic `build/sffi/libspl_metal.dylib`; `292` (Xcode `.gputrace` GUI capture artifact vs compute/timestamp probe) remains documented as native compute/probe evidence without `.gputrace`.
- **2026-12-09 Re-check (`TODO 292`):** Standalone `tmp/macos_metal_glass_receipts_native` (`868b93d4c2cc586a526870ca96ac8a25571c9f60d60ebb868930d12a272b66a7`) also passes with real `device_readback` on Apple M4 (`libspl_metal.dylib` `07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), while interactive Xcode `.gputrace` GUI capture (`TODO 292`) remains open (not runnable headlessly without Xcode Metal Frame Capture UI).

## 2026-12-12 Apple M4 — TODO 292 `.gputrace` residual discharged

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5), release/1.0.0.
- **Change:** `src/runtime/spl_metal/spl_metal.m` gains `spl_metal_capture_begin_raw(device, path_ptr, path_len)` / `spl_metal_capture_end()` (MTLCaptureManager, `MTLCaptureDestinationGPUTraceDocument`); requires `MTL_CAPTURE_ENABLED=1`. No GUI needed.
- **Commands:** `sh scripts/build/build_spl_metal.shs` (dylib SHA-256 `11b01bff134675e3f9ec4c2705413c0dc21e1b03e918c2c6d8d8e299855432d6`);
  `clang -O2 test/fixtures/runtime/metal_gputrace_capture.c -Lbuild/sffi -lspl_metal -Wl,-rpath,$PWD/build/sffi -o cap && MTL_CAPTURE_ENABLED=1 ./cap frame.gputrace`
- **Result:** `PASS metal_gputrace_capture frame.gputrace`, exit 0; bundle 1.6M with `capture`, `device-resources-*`, `index`, `metadata`; `plutil -p metadata` → `DYCaptureEngine.captured_frames_count => 1`, `DYCaptureSession.deviceId => 1`, `graphics_api => 1` (Metal).
- **Disposition:** TODO 292 closed.
