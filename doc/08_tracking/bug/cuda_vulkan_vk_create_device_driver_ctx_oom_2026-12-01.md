# cuda_vulkan: `vkCreateDevice` fails transiently with VK_ERROR_INITIALIZATION_FAILED (driver context-buffer OOM)

- **Date:** 2026-12-01
- **Status:** mitigated in-repo (src/lib retry for callers that name cuda_vulkan); cause is outside the repo
- **Host:** NVIDIA GB10 (aarch64, unified memory), driver 580.x, GPU shared by many sessions
- **Owner order:** "CUDA context creation fail should be fixed" (cuda_vulkan lane)
- **Related:** `cuda_context_create_transient_oom_2026-12-01.md` (cuCtxCreate, PR #13309),
  `vulkan_runtime_init_nvidia_create_device_contention_2026-11-13.md` (seed-side 750 ms retry)

## Symptom

`Engine2D.create_requested_backend(.., "cuda_vulkan")` / `probe_backend_viable("cuda_vulkan")`
intermittently fail with
`runtime-init: vkCreateDevice(device 0 of 2, queue family 0, 5 attempt(s)): VK_ERROR_INITIALIZATION_FAILED (-3)`.
An earlier bad window had 12 of 20 cuda_vulkan processes failing. Only the seed's
`vk_create_device_with_retry` (5 attempts, 750 ms of sleep) stood between the lane and
the failure.

## The VkResult (measured, not guessed)

The seed already reports the VkResult (`rt_vulkan_get_last_error`), so no seed change
was needed. A plain C probe (no Simple code, no retry: `dlopen libvulkan.so.1`,
`vkCreateInstance`, `vkCreateDevice`/`vkDestroyDevice` in a loop, VkResult, a
CLOCK_REALTIME stamp and `/proc/buddyinfo` order-9 free blocks per attempt; kernel
log via `journalctl -k`). Run inside the shared GPU perf lock, seed-independent:

| phase | attempts | failed | codes |
|---|---|---|---|
| A: 4 concurrent processes x 20 | 80 | 4 | all -3 |
| B: 2 processes x 20 while one process holds CUDA contexts (it got 35, then `cuCtxCreate` = 2 OOM) | 40 | 8 | all -3 |
| C: 1 process x 20, serial, right after B | 20 | 13 | all -3 |

Every failure is **VK_ERROR_INITIALIZATION_FAILED (-3)**. None is
`VK_ERROR_OUT_OF_DEVICE_MEMORY` (-2) or `VK_ERROR_OUT_OF_HOST_MEMORY` (-1).

## Shared cause with the cuCtxCreate OOM

Correlated per attempt against the kernel log and buddyinfo:

| attempts | n | NVRM `kgrctxAllocMainCtxBuffer ... NV_ERR_NO_MEMORY` in the same second | order-9 free = 0 |
|---|---|---|---|
| failed | 25 | **21** | **24** |
| succeeded | 115 | 13 | 13 |

613 NVRM lines in the 90 s window, dominated by
`kgrctxAllocMainCtxBuffer` / `kgrctxAllocCtxBuffers` / `_memdescAllocInternal`
`NV_ERR_NO_MEMORY` (134-136 each), the same events the cuCtxCreate investigation
recorded. So `vkCreateDevice` -3 here is the driver failing to allocate a graphics
context buffer from fragmented host memory (no free 2 MiB blocks), surfaced by the
Vulkan driver as INITIALIZATION_FAILED rather than an OOM code. The 2026-11-13
"driver-side limit on concurrent clients" reading is superseded for this host:
phase C failed 13 of 20 with ONE client. It cannot be fixed in-repo; it clears
when kcompactd or another process frees contiguous memory.

Timing: a failed attempt took 152 ms to 8.9 s (median 933 ms); a success 170 ms to
9.1 s (median 568 ms). The longest serial failure run in phase C was 5 attempts
(about 4 s) before a success.

## Fix (src/lib only, no seed change)

Same policy as `CudaSession.init_with_retry`:

- `VulkanSession.init_with_retry()` (`vulkan_session.spl`): re-runs `init()` only when
  it fails at `vkCreateDevice` with -3 (`vulkan_init_error_create_device_result`
  parses the seed's error text), after 50, 100, 200, 400, then 800 ms.
- **Process-wide budget** `VK_CREATE_DEVICE_RETRY_BUDGET_MS` = 10 s, reserved with a
  lockless CAS on one `AtomicI64`. As on CUDA it counts sleeps only. A first draft also
  charged the failed attempts' wall time; under a CUDA-context contender one seed-level
  init (5 driver attempts) alone took over 10 s, so that draft never retried in exactly
  the window it exists for (fresh-process A/B round 1: the one fix-side failure carried
  no retry).
- **Per-call cap (review of #13370):** a named call stops at 8 inits or when the next retry
  would end past 10 s of wall time since its first attempt (attempts included), whichever
  comes first; both are checked before reserving from the shared budget. On a host where
  -3 is permanent a named call therefore costs at most 8 inits (each up to 5 driver tries
  plus the seed's 750 ms), instead of ~16 inits and >= 22 s. A single attempt longer than
  10 s still gets no retry: the ceiling trades that case for bounded startup.
- **Who retries:** callers that name cuda_vulkan: `CudaVulkanBackend.init`
  (`create_with_backend` / `create_requested_backend`), `Engine2D.probe_backend("cuda_vulkan")`
  and `probe_backend_viable("cuda_vulkan")` (through `probe_cuda_vulkan_2d_with_retry` /
  `vulkan_shared_session_with_retry`).
- **Who makes ONE attempt:** `probe_cuda_vulkan_2d()`, `vulkan_shared_session()`, and the
  candidate probes `probe_backend_candidate` / `probe_backend_viable_candidate` used by
  auto selection; the viable candidate fails fast with the VkResult before creating.
- A failed retry names its attempts:
  `... VK_ERROR_INITIALIZATION_FAILED (-3) after 8 init attempt(s), 3150 ms backoff, 3150 ms total`.
- Spec hook `vulkan_init_inject_create_device_failure_for_spec(n)` makes the next n inits
  fail with a synthetic -3 before reaching the driver.

**Plain `vulkan` lane (owner decision, follow-up PR):** the same policy, cap and ceiling.
A caller that names "vulkan" retries -3: `create_requested_backend("vulkan")` and
`create_vulkan_backend_shared` (`VulkanBackend.init_shared_with_retry`),
`probe_backend("vulkan")` and `probe_backend_viable("vulkan")`. ONE attempt: `init_shared`,
the candidate probes, and `create_auto_lane`, which picks "vulkan" as a candidate and
now gates on one `vulkan_shared_session()` attempt before the named create (a valid
session is cached, so that create never retries). Spec:
`test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl`.

## Evidence

Spec `test/01_unit/lib/gpu/engine2d/vulkan_create_device_retry_spec.spl` (seed
`2452139b6d7fa17e`): red on `release/1.0.0` `d447e0775b8` (0 of 5, the API does not
exist), green with the fix (6 of 6): parse, policy, candidate = one attempt with the
VkResult in the reason, explicit name = recovers two injected -3 and the lane comes up,
cap and ceiling limits, persistent -3 = stops after 8 inits and names them. One green run hit
a real bad window: the explicit probe retried 15 times (2 injected + 13 real -3) and
the lane came up.

Fresh-process A/B of a named cuda_vulkan create under a CUDA-context contender: see the
PR body (measured inside the GPU perf lock).

## Follow-up 2026-12-03: match the CUDA retry cadence (todo 512)

PR #13948 established on the same GB10 host (`NVRM kgrctxAllocMainCtxBuffer NV_ERR_NO_MEMORY`)
that each retry attempt is an independent draw while free high-order host blocks are scarce,
so sleeping 400/800 ms buys nothing and an 8-attempt cap stops early with half the 10 s wall
ceiling unused. The Vulkan retry path now uses the same cadence and limits:

- `src/compiler_rust/runtime/src/vulkan_create_device_retry.rs`:
  `VK_CREATE_DEVICE_RETRY_DELAYS_MS` changed from `[50, 100, 200, 400]` (5 attempts, 750 ms)
  to `[50, 100, 200, 200, 200]` (6 attempts in the same 750 ms total sleep cap).
- `src/lib/gc_async_mut/gpu/engine2d/vulkan_session.spl`:
  `vk_create_device_retry_delay_ms` backs off `50, 100, then 200 ms` per attempt
  (`VK_CREATE_DEVICE_RETRY_MAX_DELAY_MS = 200`), and `VK_CREATE_DEVICE_MAX_ATTEMPTS = 48`
  serves as the backstop for instant attempts under the 10 s wall ceiling
  (`VK_CREATE_DEVICE_RETRY_CEILING_MS = 10000`) and 10 s process-wide sleep budget
  (`VK_CREATE_DEVICE_RETRY_BUDGET_MS = 10000`). Candidate/auto probes still make one init
  attempt. Extracted `vk_create_device_attempts` / `_vk_reserve_next_retry_ms` for deterministic
  wall-ceiling and budget testing.
- `src/lib/gc_async_mut/gpu/engine2d/backend_cuda_vulkan.spl` and `engine.spl`:
  preserve `vk_sess.init_error` (with `"shared-session-invalid"` fallback) in `BackendProbeResult`
  and `CudaVulkanBackend.last_error` so retry attempt counts and backoff remain visible.
- Tests: `cargo test -j4 -p simple-runtime --lib vk_create_device_retry` (8/8),
  `vulkan_create_device_retry_spec.spl` (8/8 interpreter and Cranelift JIT, including 12
  injected `-3`s on `probe_backend_viable("cuda_vulkan")` past the old 8-attempt cap), and
  `vulkan_named_retry_spec.spl` (4/4 interpreter and Cranelift JIT, including 12 injected `-3`s
  on `create_requested_backend(64, 64, "vulkan")`).

## Follow-up 2026-12-04: full host memory exhaustion (todo 512)

With no memory left no retry can produce a device, so the contract is fail-closed.
Verified on the GB10 (seed `bin/local/simple`), every run under
`systemd-run --user --scope -p MemoryMax` (6-8G) plus a per-run limit:

- `MemoryMax` <= 1150M: the cgroup OOM killer SIGKILLs the interpreter while it
  loads, before any GPU call. A memcg limit kills rather than failing an
  allocation, so it cannot exercise the driver path.
- `ulimit -v` 1.5-2G: the runtime allocator aborts during startup (rc 134),
  again before any GPU call.
- `ulimit -v` 2.5-12G: the cuda lanes fail with no device. The cuInit status was
  read at two limits: 8G returns `CUDA_ERROR_OUT_OF_MEMORY` (2); 3G returns
  `CUDA_ERROR_OPERATING_SYSTEM` (304), where `vkCreateInstance` also reports
  `ERROR_INCOMPATIBLE_DRIVER`. No hang (whole run ~4-6 s, `cuInit` is cached in a
  `OnceLock`, so no retry), no crash, and `create_with_priority` lands on
  `vulkan` or `cpu`. 60 failed creates kept the fd count flat.
- Defect found and fixed: the cuInit status was hidden. `cuda` reported a bare
  `CUDA runtime unavailable`; `cuda_vulkan` blamed
  `CUDA external memory/semaphore interop unavailable or device UUID mismatch`.
  Both now read `CUDA runtime unavailable (cuInit: CUDA_ERROR_OUT_OF_MEMORY (2))`
  (`cuda_runtime_unavailable_reason`, `backend_cuda.spl`; cuda_vulkan checks
  `cuda_available()` before the interop probe). 304 is now named.
- Persistent `cuCtxCreate` OOM (injected 100000x): the named `cuda` create
  returns Err after 48 attempts / 9150 ms backoff (9.2 s wall); the next 10
  `cuda` / `cuda_vulkan` creates (after a warm-up create) take 153 ms in total (shared budget spent); fds
  stay flat (47 -> 47) after the one-time shared Vulkan session open (~29 fds,
  kept for the process); `create_with_priority(["cuda", "cuda_vulkan"])` is `cpu`.
  fd count is a proxy for driver handles, not a device-side census.

Spec: `test/02_integration/gpu/gpu_create_memory_exhaustion_spec.spl` (3/3; run it
also under `ulimit -v 8388608` to exercise the cuInit example).
