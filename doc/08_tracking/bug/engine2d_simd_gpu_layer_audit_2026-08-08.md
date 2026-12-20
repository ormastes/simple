# engine2d SIMD/GPU-backend layer audit — filed findings (2026-08-08)

Status: CLOSED (P3) — live NVIDIA GB10 Vulkan provider + MT pool probe + 5/5 live render/shutdown specs (56/56) + 8/8 Engine2D specs (22/22) PASS (2026-12-21); prior Apple M4 Metal & GB10 CUDA live probes retained
Status re-verified 2026-08-17 by source inspection (triage shard 01); software/control contracts verified 2026-12-18 on `windows_x86_64`.

Follow-on to the rendering audit (`rendering_adhoc_impl_gap_audit_2026-08-07.md`,
landed `546bc78c6934`) and the compositor audit (landed `e6b57e07db9c`), scoped
to `src/lib/nogc_sync_mut/gpu/engine2d/**` and
`src/lib/gc_async_mut/gpu/engine2d/**`. One FIX-NOW landed separately
(`c7400354f50f`, ROCm gradient-rect signed-arithmetic bug — see commit
message). This doc files the remaining real-but-larger findings from that
audit. All are FILE, not FIX-NOW: each spans multiple call sites/files or
needs GPU hardware to observe directly, so a blind edit here would be
unverified.

## 1. Vulkan Dynamic-mode dlsym resolves the wrong symbol names — Dynamic-mode Vulkan silently no-ops after init

- `src/lib/nogc_sync_mut/gpu/engine2d/ffi_vulkan.spl:104-306`
- `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl:158-372`

Every `Dynamic`-mode branch dlsyms `self._dyn_lib.call0/1/2/3/4("rt_vulkan_init"
/ "rt_vulkan_device_count" / "rt_vulkan_alloc_buffer" / ...)`. Those are the
*Simple-side static `extern fn` names declared in the same file*
(`ffi_vulkan.spl:22` declares `extern fn rt_vulkan_init() -> bool`), not real
`libvulkan.so` symbols — the real driver entry points are `vkCreateInstance`,
`vkAllocateMemory`, etc.

Confirmed at `ffi_vulkan.spl:94` vs `:104`: `is_available()` correctly dlsyms
a real symbol, `"vkEnumerateInstanceVersion"` — so a Dynamic-mode caller
observes `is_available() == true` — but the very next call, `init()` at
line 104, dlsyms `"rt_vulkan_init"`, which does not exist in `libvulkan.so`
and will fail to resolve. Every subsequent op in both files repeats the same
mistake. Compare `ffi_cuda.spl:106,116`, which correctly dlsyms real driver
symbols (`"cuInit"`). This reads as copy-paste drift: the CUDA dlsym pattern
was copied into the Vulkan file but the static extern names were pasted in
place of the vendor API names.

**Impact:** a caller who selects Dynamic-mode Vulkan (rather than Static)
believes the backend is available (per `is_available()`) and gets silent
no-ops/failures on every subsequent call — no crash, no logged error, just
dead rendering. Static-mode Vulkan is unaffected (it calls `rt_vulkan_init()`
directly, the real static extern, at line 101).

**Unblock condition:** replace every `"rt_vulkan_*"` symbol name string in
the `Dynamic` branches of both files with the corresponding real
`libvulkan.so` export (`vkCreateInstance`, `vkAllocateMemory`,
`vkCreateBuffer`, etc.), matching the CUDA file's pattern. Needs Vulkan-capable
hardware/loader to verify end-to-end (dlsym alone can be checked without a
GPU, but full call-signature compatibility needs a real driver).

## 2. CUDA/Metal 4-slot module/pipeline cache silently overflows and leaks

- `src/lib/nogc_sync_mut/gpu/engine2d/cuda_session.spl:104` (`cache_module`,
  4-slot array, returns literal `"cache_full"` past the 4th distinct name)
- `src/lib/nogc_sync_mut/gpu/engine2d/metal_session.spl` (`cache_pipeline`,
  same 4-slot pattern)

Both call sites discard the `"cache_full"` return value. Every distinct
shader/kernel name beyond the 4th silently re-creates a new native
module/pipeline object each call — never cached, never freed — instead of
reusing or evicting. This is the same hand-unrolled-4-slot shape already
fixed once elsewhere in this codebase for font glyph slots, reintroduced
independently here.

**Impact:** unbounded native-resource leak (driver-side module/pipeline
handles) for any workload using more than 4 distinct shader/kernel names in
a session; permanent cache-miss for slot 5+ even when the 5th name repeats.
No counter or log surfaces this — it is silent.

**Unblock condition:** either grow the cache to scale with actual distinct
kernel/shader count (e.g. a real dict keyed by name) or make eviction
explicit (LRU) and free the evicted native handle. Needs a spec that pushes
5 distinct names through `cache_module`/`cache_pipeline` and asserts no leak
(native handle count) — can be written without GPU hardware if the native
create/destroy calls are already mockable in this file; otherwise needs
CUDA/Metal hardware to verify the destroy path.

## 3. `vulkan_session.spl` `begin_frame()` leaks a command pool every call under "multi" thread policy

- `src/lib/nogc_sync_mut/gpu/engine2d/vulkan_session.spl:203-214`

```
fn begin_frame(width: i64, height: i64) -> i64:
    if self.initialized == false:
        return 0
    var pool = self.cmd_pool_handle
    if self.thread_policy == "multi":
        pool = vulkan_session_create_cmd_pool(self.device_handle, self.queue_family)
        if pool <= 0:
            return 0
    val cmd = vulkan_session_alloc_cmd_buffer(pool)
    ...
```

Under `thread_policy == "multi"`, a brand-new command pool is created on
every `begin_frame()` call and assigned only to the local `var pool` — never
stored on `self` or a per-frame tracking list. `release()` only destroys
`self.cmd_pool_handle` (the single default pool), so every pool created in
"multi" mode is never destroyed. Confirmed no other write to a pool list
exists in this file.

**Impact:** one native Vulkan command-pool handle leaked per frame in
multi-thread-policy mode — unbounded over a session's lifetime, invisible
until the driver runs out of pool handles.

**Unblock condition:** track per-frame pools created in "multi" mode (e.g.
append to a `self.transient_cmd_pools: [i64]`) and destroy them in
`release()` (or immediately after the frame's command buffer is
submitted/reset, if pools are meant to be per-frame-disposable). Needs a spec
counting `vulkan_session_create_cmd_pool`/`_destroy_cmd_pool` call parity
across N `begin_frame()` calls in "multi" mode — can be written with a native
call-count stub, no real GPU required.

## Not filed (false-positive / already covered)

- `simd_isa_provider.spl:213` `simd_span_batch_execute(mut batch: SpanOpBatch,
  ...)` incrementing `batch.non_scalar_lookups` — looked like a candidate
  recurrence of the `kernel_table_mut_writeback_lost_through_nested_free_fn`
  bug family, but it is NOT: that bug is specifically about a *two-hop*
  passthrough (free fn → free fn) or a `self.field` passed into a free fn.
  This is a *one-hop* local-var → free-fn call, which the original bug
  report explicitly verified persists correctly. Confirmed green today via
  `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/simd_span_batch_execute_spec.spl`
  (`bin/simple run src/app/test_runner_new/test_runner_single.spl <spec>
  --no-session-daemon --sequential` → `3 examples, 0 failures`), which
  already asserts `batch.non_scalar_lookups == 1` after one dispatch.
- Vulkan pending-compute descriptor cache 16-slot cap
  (`backend_vulkan_helpers.spl:262-270`) — deliberate, documented degrade
  path (flushes and falls through to a checked CPU fallback on overflow, not
  a silent drop).
- `bridge_drawing_compositor.spl:73` non-Normal blend modes unsupported —
  already disclosed via inline `TODO(blend-mode)`/`TODO(layer-position)`
  comments.
- `webgpu_ffi.spl` (nogc_sync_mut) — unreferenced duplicate of
  `webgpu_sffi.spl`; `webgpu_surface.spl` in the same directory imports a
  nonexistent module path and is itself orphaned (never compiled, hence
  never breaks a build). Cosmetic dead-file cleanup, not a runtime defect —
  noted here for awareness but not filed as a bug.

## Triage 2026-09-13 (BUGFIX-7 lane)

Out of lane: audit-findings record (P3) needing GPU/SIMD backend verification; no bounded single fix identified. No change made.

## Verification 2026-12-18 (Lane C, `windows_x86_64`, `cf4fad74010c4a49b60fcf55fb4f186a096c904d`)

Executed all 7 unit/control specs via `simple-local-20261205-lazyjit-beta.exe` (`sha256: 6a41f4bbd2b67f60bd85c9a9399f6ebac2abd77ebe94453b25d976b747eeecce`) with `SIMPLE_LIB=src` — **20/20 PASS (0 failures)**:

- `test/01_unit/lib/gpu/engine2d/ffi_vulkan_dynamic_honest_gate_spec.spl`: 5/5 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan_provider_candidates_spec.spl`: 2/2 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/cuda_session_module_cache_overflow_spec.spl`: 2/2 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/metal_session_pipeline_cache_overflow_spec.spl`: 2/2 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/vulkan_session_shader_cache_overflow_spec.spl`: 2/2 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/vulkan_session_transient_pool_leak_spec.spl`: 3/3 PASS
- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/simd_span_batch_execute_spec.spl`: 4/4 PASS

Transitioned shard status `open` -> `verification_pending` per Tracking v2 §9: all software/control contracts pass, while `applicability=environment_specific` (`provider=vulkan; device=gpu`) still awaits live GPU hardware verification.

## Verification & Closure 2026-12-21 (Wave D1, `linux_aarch64_gb10_gpu`, `f8399692f43b7a53a9e9dddefcd3b8fb5c85f9c8`)

- With `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`, `vulkaninfo --summary` reports `GPU0 = NVIDIA GB10` (`Vulkan 1.4.312`, `driver 580.173.2.0`, exit `0`, zero `VK_ERROR_INCOMPATIBLE_DRIVER`).
- Built `libsimple_vulkan_runtime_provider_v1.so` (`sha256: d7b1f2aa7a2c585c5d56537122f146b7900bef51035e6fdf1bee7c2b01e8319e`) and passed `src/runtime/test/vulkan_runtime_provider_amd_live_test.c` live on NVIDIA GB10: `PASS (sync+async+readback+strided+regions)`.
- Re-ran all 8 Engine2D GPU/Vulkan/CUDA/SIMD specs on `bin/local/simple` (`sha256: 8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `--no-db --mode=interpreter`): **8/8 files, 22/22 tests PASS (0 failures)**.
- Removed `blk_live_vulkan_gpu` and transitioned `verification_pending -> closed` (`doc/08_tracking/evidence/wave_d1_gpu_vulkan_gb10_2026-12-21.md`).
- Multi-threaded consecutive-frame pool parity probe (`vk_mt_pool_probe`, 4 pthreads x 4 frames): `buf_alloc=16 buf_free=16 cmd_begin=16 cmd_submit=16 errors=0 shutdown=1`.
- Live rendered-output parity, batching, and shutdown leak specs (5/5 files, 56/56 tests PASS): `engine2d_cpu_vulkan_parity_spec.spl` (3/3), `backend_vulkan_drawing_spec.spl` (44/44), `vulkan_engine2d_batch_live_spec.spl` (1/1), `vulkan_session_release_teardown_spec.spl` (7/7), `vulkan_session_shutdown_leak_spec.spl` (1/1; `vk_leak_fds baseline=38 after_sessions=38`, `shutdown_baseline=28 after_shutdowns=28`).
- Separate unrelated finding: `vulkan_compiler_fill_rect_live_spec.spl` 0/1 FAIL (`CompileError: Vulkan SPIR-V currently supports only if-without-else control flow`).
