# Vulkan full-frame readback spends its time copying into the host mirror (2026-12-01)

**Status:** FIXED (P2) — perf. Backend part fixed 2026-12-01 (`work/vulkan-readback-inplace-20261201`), R5 callers fixed 2026-12-03, and single-pass JIT readback / C-provider fixes verified 2026-12-08 on ARM64 NVIDIA Thor Vulkan. (Separate DrawIR residue is tracked in `host_compositor_draw_ir_frame_residue_2026-12-03.md` / `.sdn`.)
The backend no longer copies or retains a frame, and a kept frame can no
longer change. The acceptance below (4K <= software, flat RSS) is met ONLY
when the caller releases each frame; no product caller does today, and for
those the 4K frame is still allocation-bound. That part needs seed S2 or
consumer changes -- see "Still open". Found by the JIT size sweep
(`doc/10_metrics/ui/gpu_offload/jit_size_sweep_2026-12-01.md`).

## Symptom

Under the JIT, a Vulkan 2D frame of 3840x2160 takes ~300 ms against 54 ms on
software, although drawing takes under 1 ms and the native download 3 ms.

## Cause

`VulkanBackend.read_pixels_with_source` (`src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`),
full-frame path under the JIT:

```
pixels = [0u32; self.w * self.h]                   # 1.6-20.7 ms at 4K
checksum = vulkan_sffi_readback_u32_into(pixels, ...)   # 3 ms at 4K
...
self.host_buf = pixels                              # 28-278 ms at 4K, 2-4.5 ms at 1080p
```

Storing the local array into the `host_buf` field is a PLACE bind, lowered by
the seed JIT to a full `rt_array_copy`; the previous mirror is never freed
(seed array reclamation S2,
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`). The
`vulkan_sffi_readback_u32_alloc` fast path is gated to the interpreter ABI and
returns `[]` under the JIT, so every JIT frame takes this route.

## Root cause, corrected

The field store is a full `rt_array_copy` into a fresh array and its previous
target is never freed -- that part stands (probe: +64.8 MB RSS per store at
4K). But the TIME is not specific to the copy: it is what a FRESH frame-sized
array costs (66 MB of runtime slots at 4K), and that cost is erratic. Measured
with the same seed, CPU-only probes:

- 30 fresh `[0u32; 8294400]` + native fill in a quiet process: flat 4.2 ms each;
- later, with other lanes running on the host, `[0u32; w * h]`
  (`rt_array_repeat`) alone: 2-340 ms each, and 70-570 ms for the first five
  readbacks of a process;
- the same native fill into an array that already exists: flat 2.4 ms, always.

The mechanism behind the slow fresh arrays is NOT located (page-fault /
huge-page compaction cost under host memory pressure is the guess; attach
profiling is blocked on this host). What is established is the lever: the old
readback made two fresh frame-sized arrays per frame (the local and the
mirror copy) and leaked one; reusing an existing array is cheap and stable.

A second defect was found on the way: under the JIT the staged present-damage
arm returned `pixels: self.host_buf`, which compiled lanes bind by REFERENCE
(the interpreter binds by value). A caller that kept such a frame saw the next
frame's repaint: `changed_px=100` in the new spec on the unpatched tree.

## Fix: explicit ownership

One rule, written at `_store_host_mirror` / `_mirror_pixels_for_caller` in
`backend_vulkan.spl`: **`host_buf` is private to the backend; the pixels of
every `Engine2DReadback` belong to the caller.** The two are never one array.

- Full download: the fresh array goes to the caller; the mirror is seeded by
  one native slot copy into the EXISTING `host_buf` (2.4 ms at 4K, no
  allocation). The interpreter keeps its by-value bind (free there).
- Damage arms: compiled lanes hand out a native copy of the mirror, the
  interpreter the by-value bind as before. This copy is new work on the JIT
  (0.55 ms per 1M px measured): it replaces the alias that let kept frames
  change. JIT `gpu_offload_gui_perf_spec` Vulkan lane, alternated A/B:
  2.9 / 4.5 ms before, 4.7 / 5.1 / 5.2 ms after (software 14-18 ms, ratchet
  556 permille, measured 297-367).
- The three CPU-fallback mirror refreshes (`_fallback_ensure_host_buf_synced`,
  the `draw_image` dirty refresh, the legacy text fallback in
  `backend_vulkan_helpers.spl`) use the same store.

Because the caller owns the frame it may release it (`rt_array_free`); the spec
does, and the backend's next readback and present are unaffected. Checked for
`VulkanBackend`, the `Engine2D` wrapper (font evidence only folds a checksum
over the pixels) and `CudaVulkanBackend` (passes the readback through): none
stores the array. Other backends were not audited.

## Evidence

`test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl`, seed
sha256 `fde4833268c47bdf`, `SIMPLE_JIT_SPEC_ENTRY=1 simple run`, GB10, NVIDIA
ICD, 12G cgroup, under the shared GPU perf lock; the host ran other lanes, so
software frames vary. 12 steady frames after 6 warm, lane order alternated
(software first / GPU first / software first / GPU first). 0 px vs software
and `device_readback` on every frame of every run.

Frames released by the caller (the spec's gate):

| | before (4 runs) | after (4 runs) |
|---|---|---|
| 1920x1080 Vulkan median, ms | 15.3 / 10.6 / 13.2 / 10.8 | 3.7 / 4.4 / 3.8 / 3.8 |
| 1920x1080 fastest software frame, ms | 15.3 / 19.6 / 8.3 / 13.4 | 9.8 / 8.8 / 8.4 / 8.2 |
| 3840x2160 Vulkan median, ms | 385 / 32.2 / 38.7 / 28.8 | 10.8 / 9.7 / 9.2 / 9.9 |
| 3840x2160 Vulkan second-slowest, ms | 459 / 35.1 / 40.6 / 29.2 | 12.2 / 10.6 / 9.9 / 10.1 |
| 3840x2160 fastest software frame, ms | 34.3 / 118 / 37.3 / 147 | 49.8 / 51.0 / 47.6 / 31.3 |
| retained per frame, 1080p / 4K | 16.4 MB / 65.6 MB (one frame) | <= 20 KB / <= 67 KB (one later run: 1.4 MB at 1080p) |
| 3840x2160 cuda_vulkan median, ms | 333 / 521 / 391 / 211 | 10.1 / 7.4 (2 runs initialised) |
| kept frame changes (staged damage, JIT) | 100 px | 0 px |

Frames kept by the caller (`VK_READBACK_SPEC_KEEP=1`, software first / GPU first):

| | before | after |
|---|---|---|
| retained per frame, 1080p / 4K | 32.6 MB / 130.4 MB (two frames) | 16.3 MB / 64.9 MB (the caller's frame) |
| 1920x1080 Vulkan median, ms | 24.1 / 14.6 | 8.0 / 8.8 |
| 3840x2160 Vulkan median, ms | 352 / 142 | 344 / 28.8 / 285 |
| 3840x2160 fastest software frame, ms | 69.8 / 232 | 65.8 / 347 / 50.2 |

Kept frames at 4K therefore still LOSE to software in two of three runs.
Samples start after 6 warm frames per lane; the slowest warm frame after the
fix was 29-32 ms at 4K (released), and 100-800 ms in the kept-frame probe.

Interpreter: ownership checks 0 px changed, damage route 200 element writes,
before and after.

### GUI content frames, kept by the caller (review follow-up)

`GuiContentEngineCache.render_selected` on the JIT Vulkan lane hands each
frame to its caller, which never releases it, and its damage frames take the
staged arm that now copies the mirror. Measured at 1280x800 (frame = 8.0 MB),
30 frames after 4 warm, static scene and a checkbox toggled every frame, four
rounds with the order alternated (before first twice, after first twice):

| | before | after |
|---|---|---|
| RSS growth per frame, MB | 27.1-30.7 (8 runs) | 18.4-21.4 (7 runs), 25.9 (1 run) |
| frame median, ms | 29.3-32.3 (8 runs) | 28.3-30.0 (6 runs), 46.5 / 47.1 (one round) |

RSS per frame does not grow; it drops by about one frame, because the full
arm no longer leaks a mirror copy. The copy on the staged arm is therefore not
an added leak here, and no consumer-side release was added. The remaining
~19 MB per frame is the pre-existing kept-frame growth (open item above).

## Still open: callers that keep (or drop without releasing) every frame

A caller-owned frame is one fresh 66 MB mapping per 4K readback. When the
caller releases it the allocator reuses the block and the frame is ~10 ms.
When it does not, the mapping cost stays (29-344 ms at 4K depending on host
memory pressure, on every lane -- software measured 66-760 ms in the same
runs) and RSS grows by one frame per readback. The backend cannot fix that:
it cannot know when a caller is done with a frame. It needs either seed array
reclamation S2 (`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`)
or the consumers (GUI content cache, web compare, IDE frame) releasing the
frame they replace. Not present-on-device: that removes the readback, a
separate item.

## Acceptance

4K Vulkan 2D frame with readback within 2x of the native download plus draw
(~10 ms), 0 px vs software, RSS flat over 30 frames. Met with released frames
(9.2-10.8 ms, <= 67 KB per frame over 12 frames); not met for kept frames, see
above.

## Consumer changes (R5, 2026-12-03)

Status stays OPEN. Four product callers now release the frame they replace:
the hosted compositor's GUI-session content frames and its Draw IR result
frame, and the IDE and Office native host loops. Numbers, binary identity and
the red runs: `doc/10_metrics/ui/gpu_offload/r5_kept_frame_callers_2026-12-03.md`.

- A holder that keeps the latest 4K frame and releases the one it replaces
  runs scene2d on Vulkan at 25-27 ms median against 46-49 ms on software in 3
  of 3 alternated pairs, 0 px, without per-frame growth.
- A holder that keeps every frame still costs one fresh mapping per frame; no
  caller change can alter that case.
- Flat over 50 frames: the direct compositor lane (216 KB per frame, frame
  2,146 KB) and the IDE host (347 KB, frame 4,500 KB). Not flat: both Draw IR
  compositor lanes and the Office host, for reasons that are not kept frames:
  `host_compositor_draw_ir_frame_residue_2026-12-03.md`.
- Callers audited and not changed (SimpleOS `DesktopShell`, Caret Suite host,
  browser shell, host-GPU daemon) are listed there with the reason for each.
- Repeated on a seed that contains #13847 (sha256 `35d215c0376238f3…`): same
  numbers, hardened and quarantine runs clean.


## 2026-12-08 Resolution (thor ARM64 NVIDIA Thor Vulkan)

- **Fixes**:
  1. `scripts/bootstrap/build-vulkan-runtime-provider.shs`: added `-Wl,-Bsymbolic` on Linux so host binary stub `rt_vulkan_*` exports do not preempt intra-DSO provider calls.
  2. `src/lib/nogc_async_mut/gpu/engine2d/sffi_vulkan.spl`: routed `vulkan_sffi_selected_device_index()` and `vulkan_sffi_selected_device_name()` through `vulkan_sffi_provider_loaded()` / `*_raw()` before touching `rt_vulkan_selected_device_*`, unblocking Cranelift JIT on `thor`.
  3. `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl` & `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`: eliminated the duplicate full-buffer GPU checksum readback (`vulkan_sffi_readback_u32_alloc` followed by `vulkan_sffi_readback_u32_alloc_checksum` in `_refresh_host_full` and `read_pixels_with_source`) via single-consume `vulkan_sffi_readback_u32_alloc_take_checksum` with mutation invalidation; reused native scratch allocation `_vulkan_readback_scratch_ptr` across frames (freed on `vulkan_sffi_shutdown`) to eliminate per-frame 33 MB `mmap`/`munmap` page-fault churn.
  4. `src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c`: `rt_vulkan_readback_u32_raw_checksum` now computes the checksum from the cached `data_ptr` copy when non-null instead of re-reading `b->mapped` a second time. (Note: verified on Thor that `0x0007` `DEVICE_LOCAL|HOST_VISIBLE|HOST_COHERENT` outperforms `0x000f` `+HOST_CACHED` at 1080p/4K, so memory type priority was kept at `0x0007`.)
- **Live Verification on `thor` (after final edits)**:
  - `test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl` (`SIMPLE_JIT_SPEC_ENTRY=1`, `released` frames):
    - `1920x1080`: `median=8907us`, `second_slowest=8933us`, `software_median=13569us`, `software_min=13312us`, `permille=656`, `mismatches=0`, `not_device=0`, `retained_kb_per_frame=7` (vs `frame_kb=16200`)
    - `3840x2160`: `median=35151us`, `second_slowest=35209us`, `software_median=50109us`, `software_min=48794us`, `permille=701`, `mismatches=0`, `not_device=0`, `retained_kb_per_frame=2` (vs `frame_kb=64800`)
    - Verdict: `4/4 PASS` (and `4/4 PASS` under `--mode=interpreter`).
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_single_pass_readback_checksum_spec.spl`: `2/2 PASS` in both `--mode=interpreter` and `SIMPLE_JIT_SPEC_ENTRY=1`.
  - Note: compiler JIT auto-reclamation design (`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md` S2) remains an orthogonal compiler/seed enhancement; DrawIR host-compositor residue is tracked in `host_compositor_draw_ir_frame_residue_2026-12-03.sdn`.
