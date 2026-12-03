# CUDA context creation fails transiently on GB10 (CUDA_ERROR_OUT_OF_MEMORY)

- **Date:** 2026-12-01
- **Status:** mitigated in-repo (bounded retry + CUresult reporting); cause is outside the repo
- **Host:** NVIDIA GB10 (aarch64, unified memory), compute mode `Default`, GPU shared by many sessions
- **Symptom:** `probe_cuda` reports `CUDA context creation failed before 2D render kernel load`;
  GUI/web lanes print `not exercised (probe not initialized)`; cuda_vulkan reports
  `shared CUDA session failed`. Same on old and new seeds.

## The CUresult (logged, not guessed)

`rt_cuda_ctx_create` (`cuCtxCreate_v2`) returns `-2` = `CUDA_ERROR_OUT_OF_MEMORY`.
`cuInit`, `cuDeviceGet` and device count always succeed. The kernel driver logs,
for every failure:

```
NVRM: ... Out of memory [NV_ERR_NO_MEMORY] returned from kgrctxAllocMainCtxBuffer(...) @ kernel_graphics_context.c:1387
NVRM: ... Out of memory [NV_ERR_NO_MEMORY] returned from _memdescAllocInternal(pMemDesc) @ mem_desc.c:1359
```

339 such events in 30 minutes on this host. That window includes this
investigation's own tight-loop probes, so the count does not measure how often
other sessions hit it.

## Root cause: outside the repo

The NVIDIA kernel driver cannot allocate a graphics-context buffer from host memory.

- A plain C program (`cuInit`, `cuCtxCreate_v2`, `cuCtxDestroy`; no Simple
  code) fails the same way: 22 of 40 fresh processes at 4-way concurrency when
  `/proc/buddyinfo` showed 0 free order-9 (2 MiB) blocks in zone Normal; 1 of 40
  when order-9 blocks were present.
- `cuDevicePrimaryCtxRetain` is no better: in alternated rounds it failed 22 and 11 of 40, against 1 and 9 of 40 for
  `cuCtxCreate`. Switching to the primary context would not fix it.
- `/proc/vmstat` showed `compact_fail 17389872` against `compact_success 793335`,
  so direct compaction fails about 95% of the time on this host. The failure
  clears when kcompactd or another process frees contiguous memory.
- It is transient in most cases. With 50/100/200/400/800 ms backoff, 8 of 120
  fresh C processes needed a retry, and all 8 recovered in 2 to 5 attempts within
  3.0 s. That is only 8 samples, and the patched Simple probe ran out of a 6 s
  budget 3 times in a worse window (order-9 at 0). A single
  failed `cuCtxCreate` costs 0.1 to 1.6 s.
- The in-process singleton is not at fault. `cuda_shared_session()` returns the
  same context on repeated calls in both the interpreter and
  `SIMPLE_JIT_SPEC_ENTRY=1`, so one process makes one create.
- Holding contexts causes the same failure. One process holding contexts runs
  out at 58 to 93 CUDA contexts: more when order-9 blocks are free, fewer when
  they are not. While it holds 93, order-9 is 0 and a fresh `cuCtxCreate` in
  another process fails 2 of 3 times. With 50 held in one process, a second
  process got only 26. This is the shared fragmentation cause, not a
  per-process cap. Note that each live context, including GPU work held by other
  sessions, consumes the same pool.

`vkCreateDevice` returning `VK_ERROR_INITIALIZATION_FAILED` under the same load
(see `vulkan_runtime_init_nvidia_create_device_contention_2026-11-13.md`) was
not tied to these NVRM events by timestamp. Whether it shares this cause, or that
document's "driver-side limit on concurrent clients", has not been tested. (One
process stops at 63 `VkDevice`s with `-3`, but a process in that state does not
make `vkCreateDevice` fail in other processes.)

## Fix (src/lib only, no seed change)

1. **Bounded retry for callers that name CUDA**, `CudaSession.init_with_retry`
   (`cuda_session.spl`). `cuCtxCreate` is retried only on
   `CUDA_ERROR_OUT_OF_MEMORY`, after 50, 100, then 200 ms per attempt (was 50, 100, 200, 400, then 800 ms until 2026-12-03; see the follow-up below).
   - **Who retries.** Any caller that names cuda or cuda_vulkan (owner order
     "CUDA context creation fail should be fixed"; coordinator decision):
     - `probe_cuda`
     - `Engine2D.probe_backend("cuda")`
     - `Engine2D.probe_backend_viable("cuda" | "cuda_vulkan")`, which is the
       gate the GUI, web and IDE specs and lanes use before creating
     - `create_with_backend`, through `CudaBackend.init` and `CudaVulkanBackend.init`
   - **Who makes ONE attempt.** Only auto/unrequested selection, which iterates
     candidates through `Engine2D.probe_backend_candidate` and
     `probe_backend_viable_candidate`: `detect_best_backend`,
     `detect_best_backend_viable`, `list_backends`, the auto lane and
     `create_with_priority` (which gates each entry on one `cuda_shared_session()`
     / `vulkan_shared_session()` attempt before the named create). They report
     the CUresult, so startup never waits on an OOM-stuck host.
   - `CudaSession.init` and `cuda_shared_session` are the one-attempt primitives.
   - `BackendProber.probe_cuda`, used by `ComputeDispatch` and
     `probe_all_summary`, never creates a context at all.
   - The policy is `cuda_ctx_create_retry_delay_ms`. Every other status fails at once.
   - Total sleep is capped at `CUDA_CTX_CREATE_RETRY_BUDGET_MS` = 10 s for the
     whole process. Every retrying init reserves its next delay from one
     `AtomicI64` with a lockless compare-exchange, so concurrent inits cannot
     each wait the full budget, and a host that never recovers pays it once.
   - **Per-call cap (2026-12-01):** one retrying init also stops at
     `CUDA_CTX_CREATE_MAX_ATTEMPTS` attempts (8 until 2026-12-03, now a 48-attempt backstop), or when its elapsed time since the
     first attempt (attempt time included) plus the next backoff would pass
     `CUDA_CTX_CREATE_RETRY_CEILING_MS` = 10 s, whichever comes first. The check
     runs before each retry, so a call can still end up to one attempt's duration
     past 10 s (the scripted 3 s-per-attempt case ends at 12350 ms). Until 2026-12-03 these were the limits of the
     `vkCreateDevice` retry too; that retry keeps 8 attempts, and both phases of a named `cuda_vulkan` call stay bounded by a 10 s ceiling each.
     `cuda_ctx_create_attempts` reads wall time through a `now_ms` closure.
   - The success path makes one call and never sleeps.
2. **CUresult surfaced.** `CudaSession.init_failure_text()` gives the CUresult
   name, attempt count and backoff. `cuda_shared_session_error()` passes it
   through to `probe_cuda`, `CudaBackend.init` and `CudaVulkanBackend.init`.
   Example: `CUDA context creation failed: CUDA_ERROR_OUT_OF_MEMORY (2) after 8
   cuCtxCreate attempt(s), 3150 ms backoff`.
3. **`CudaFfi.ctx_create` now returns the negative CUresult** instead of 0, so
   the injected-FFI path can be classified and retried too.
4. **Context leak fixed.** When the 2D PTX module failed to load,
   `cuda_shared_session()` returned a live, uncached context, and the next call
   created another. It now releases that context and reports the module failure
   (`_cuda_2d_kernel_gap`).

Spec: `test/01_unit/lib/gpu/engine2d/cuda_session_contract_spec.spl`.
- Red: 11 passed, 3 failed; later the probe/explicit cases failed against the
  previous head (`cuda_ctx_create_attempts` did not exist).
- Green: 16/16 in the interpreter and under JIT. The cases drive the real
  `cuda_ctx_create_attempts` with injected create and sleep closures. Covered:
  the probe path makes one attempt and never sleeps on `-2`; the explicit path
  recovers `-2,-2,handle` after sleeping 50 and 100 ms; one shared atomic budget
  caps a persistent `-2` across inits (16 attempts and 9550 ms, then 350, then
  50, never above 10 s); non-OOM statuses are never retried; CUresult names.
- Per-call cap: each call in the shared-budget case now stops at 8 attempts
  (3150 ms), and a scripted 3 s create stops at the 10 s wall ceiling after 4
  attempts. The real-device explicit example asserts bounds (3..8 attempts or a
  named CUresult), not an exact count: a real OOM window on this host added
  attempts (5 to 9) and made the old `attempts=3` assertion flaky on every tree.

## Evidence (A/B, fresh processes)

Seed `bin/local/simple`, sha256 `db800f2d82523104`, features vulkan and cuda.

**This table was measured at the first PR head, where `probe_cuda` already retried.**
Callers that name CUDA still retry; only candidate-iterating auto selection
makes one attempt.

Method: each run is one fresh process running a probe script that calls
`probe_cuda()` and then `probe_cuda_vulkan_2d()`. Base is the unpatched tree at
`f47ed73a8d1`. Base and patch alternate per process, with the same script on
both sides. Other sessions were using the GPU throughout. Order-9 free blocks
ranged from 0 to about 3000 during the runs.

| condition | base: cuda ok | patch: cuda ok | base: cuda_vulkan ok | patch: cuda_vulkan ok |
|---|---|---|---|---|
| serial, interpreter | 20/20 | 20/20 | 20/20 | 20/20 |
| 4 concurrent loops, interpreter | 16/20 | **20/20** | 20/20 | 20/20 |
| serial, `SIMPLE_JIT_SPEC_ENTRY=1` | 7/10 | **10/10** | 10/10 | 10/10 |
| total | 43/50 | **50/50** | 50/50 | 50/50 |

In an earlier patched-only round taken while order-9 sat at 0, recoveries
needed 2 to 11 attempts. Three processes exhausted that run's then-6 s budget
(since raised to 10 s), and 12 of 20 `vkCreateDevice` calls failed; see Residual.

## Residual

- If no contiguous memory comes free within 10 s of process-wide backoff, the
  probe still fails, now with the full CUresult text. Nothing in user space can
  compact host memory without root (`/proc/sys/vm/compact_memory`).
- `vkCreateDevice` -3 has the same cause and the same policy since #13370:
  `cuda_vulkan_vk_create_device_driver_ctx_oom_2026-12-01.md`.

## Follow-up 2026-12-03: the retry gave up at 8 attempts (todo 512)

After the bounded retry, fresh processes naming `cuda` still ran on the CPU.
Every such failure had the same reason text: `CUDA_ERROR_OUT_OF_MEMORY (2)
after 8 cuCtxCreate attempt(s), 3150 ms backoff`. No other process held the
GPU at any of the 8 failing launches (`nvidia-smi --query-compute-apps`), so it is
not contention for the device.

Measured with plain C (`cuInit`, `cuDeviceGet`, `cuCtxCreate_v2`), one fresh
process per run, arms alternated:

- **It tracks how scarce free high-order blocks are.** Unprimed one-shot
  creates, by `/proc/buddyinfo` zone Normal at launch: 17 of 17 succeeded with
  a free order-10 (4 MiB) block, 10 of 12 with order-9 blocks but no order-10,
  and 4 of 11 with neither. This is a correlation from a snapshot taken before
  the launch; the size the driver asks for was not established.
- **Each attempt is an independent draw; sleeping longer buys nothing.**
  Retrying until success (30 s wall, 50 processes per arm), the attempts needed
  were the same at an 800 ms and a 250 ms cadence (median 5.5 in both, range 2
  to 11 and 2 to 29), so the time to recover scaled with the sleep: median
  4.4 s against 2.2 s. 0 of 160 processes failed within 30 s.
- A failed attempt costs 60 to 350 ms. The old policy made 8 attempts in about
  4.5 s and stopped with half of its 10 s ceiling unused.
- Faulting and releasing transparent huge pages before the create (512 MiB or
  2 GiB, `MADV_HUGEPAGE`) does not help: 33 and 34 of 40 one-shot creates
  succeeded against 31 of 40 without it, and the priming itself took up to
  12 s. Not adopted.

Fix (`cuda_session.spl` only): the backoff is 50, 100, then 200 ms per
attempt, and the 10 s wall ceiling is the bound. `CUDA_CTX_CREATE_MAX_ATTEMPTS`
is now a 48-attempt backstop for attempts that return at once. The process-wide
10 s sleep budget, the one-attempt candidate paths and the success path (one
call, no sleep) are unchanged. A host that never recovers now waits about 10 s
once per process instead of about 4.5 s, and reports the same CUresult text
with the real attempt count.

Evidence. Seed sha256 `ea197a5440096eb5` (a pinned copy; `strace` showed it
reads `src/lib` from the measuring worktree). One fresh process per run
creates a 256x256 engine with `create_with_backend("cuda")`, draws 2 frames
and reads each back. Base `5f2c3575639` and fix alternate per process, and
the order alternates per pair. Load 27 to 43, 8 to 13 of 25 launches per arm
with no free order-10 block at launch.

| run | base: 2 of 2 frames from the device | fix |
|---|---|---|
| base only, 20 processes | 17 of 20 | - |
| A/B round 1, 25 pairs | 23 of 25 | 25 of 25 |
| A/B round 2, 25 pairs | 22 of 25 | 25 of 25 |
| total | 62 of 70 | **50 of 50** |

In round 2 the fix arm needed 1 attempt in 15 runs and 2 to 8 in 5; the other
5 recovered on attempt 10, 11, 12, 13 and 29 (1.6 to 5.4 s of backoff), which
the 8-attempt cap would have left on the CPU.

Spec: `cuda_session_contract_spec` red 16 passed / 4 failed against the old
policy, green 20 of 20 in the interpreter and under `SIMPLE_JIT_SPEC_ENTRY=1`.
The new case scripts 19 OUT_OF_MEMORY results at 150 ms each and then a handle
(recovers on attempt 20 at 6550 ms), and a host that never recovers (stops
after 30 attempts at 10050 ms with status 2).

Probe-gated spec, same seed and trees: `gpu_offload_web_cuda_device_spec`
(8 gates on `Engine2D.probe_backend_viable("cuda")`), 10 alternated pairs,
about 2 minutes per run.

| pairs | host | base: runs with every gate exercised | fix |
|---|---|---|---|
| 1 to 8 | not sampled during the runs | 7 of 8 (one run: 4 gates `not exercised`) | 8 of 8 |
| 9 and 10 | memory exhausted (sampled after pair 10) | 1 of 2 (4 gates) | 0 of 2 (2 and 8 gates) |

Right after pair 10 the host had 118 of 121 GB in use and 0 GB free (other
sessions' native builds held about 100 GB), with 0 free order-9 and order-10
blocks and 215 free order-8 blocks. In that state the 2-frame cell above ran
on the device in 3 of 5 fix runs and 1 of 2 base runs; one fix run that
succeeded needed 28 attempts. The fix does not make a memory-exhausted host
reliable. The spec printed only `probe not initialized` for these gates, so
their CUresult was not captured; it now prints the probe's reason.

Cost on the success path (one attempt, no sleep, unchanged code path): wall
median 11 s for both arms over the A/B runs that reached the device (base 45,
fix 50). Max RSS was 1.02 to 1.10 GB on both arms (`/usr/bin/time`, 2 runs per
arm on the exhausted host; 3 of those 4 runs fell back to the CPU).

Residual: a host where no attempt succeeds within 10 s still fails, with the
CUresult text. `vkCreateDevice` keeps its own 8-attempt, 800 ms policy
(`VK_CREATE_DEVICE_MAX_ATTEMPTS`); the cadence result above was measured for
`cuCtxCreate` only, so the `cuda_vulkan` and `vulkan` lanes were not changed
(row 801).
