# TODO: GPU offload follow-ups after the 2026-12-01 replan

Owner order (2026-12-01): every open GPU offload follow-up is tracked here and
in `todo_db.sdn` (rows 511-526), lands on `release/1.0.0`, and is fixed. Plan
of record: [gpu_offload_replan_for_fable_2026-12-01.md](../../03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md).

Each section repeats its row description verbatim so
`scripts/check/sync-tracking-db-status.shs` can find it. A row is closed only
by the PR that fixes it, with the evidence named there.

## 511

GPU frame memory per frame: GPU lanes still grow host RSS per frame at large sizes; bound the per-frame allocation. Owner lane: work/gpu-frame-memory-20261201

Record: `doc/08_tracking/bug/web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`.

IDE frame, software lane included (2026-12-03, seed a02ac5ab): 154 MB of array
capacity per released 3840x2160 frame was three things. (1) The SFNT run cache
held 64 runs and an IDE frame draws 8 + 2 per visible line (~180 at 4K), so
every run was rasterized again every frame and the JIT kept what each miss
allocated; the cache now holds 256. (2) `emu_draw_image_blend` kept its region
read and its blend result per text run on the software core; both are released.
(3) `ide_render_gui_frame` builds an engine per frame and the JIT keeps the
dead engine's framebuffer (row 611); `IdeGuiFrameEngine` retains one engine
per window and the native IDE host uses it. After: 0.5 MB per frame retained,
65 MB per frame one-shot (row 611's share). Still open: a scene that scrolls
past 256 distinct runs leaks per evicted run, and GPU lanes were not measured.
Spec: `test/05_perf/gui/ide_retained_engine_frame_leak_spec.spl`.

## 512

CUDA context creation fails intermittently on the shared GB10 inside specs (1 of 2 runs, old and new seed); specs report not exercised instead of passing. Owner lane: work/cuda-context-reliability-20261201

## 513

Font atlas restore copies the whole glyph atlas on every font face switch. Owner lane: work/font-atlas-switch-20261201

Record: `doc/08_tracking/bug/font_atlas_restore_copies_atlas_per_face_switch_2026-12-01.md`.

## 514

Vulkan readback at 1920x1080 intermittently mismatches software by 28 px (one occurrence, not reproduced). Owner lane: work/vulkan-1080p-mismatch-20261201

Record: `doc/08_tracking/bug/vulkan_readback_1080p_intermittent_28px_mismatch_2026-12-01.md`.

## 515

One-shot CLI entries must pin the software lane at the call site: the auto lane pays about 300 ms Vulkan start per process at 1280x720 and above. PR 13286 follow-up. Owner lane: work/gpu-small-fixes-20261201


## 516

Non-Linux auto lane probe order lists cuda before vulkan; vulkan should be probed first as on Linux. PR 13286 follow-up. Owner lane: work/gpu-small-fixes-20261201


## 517

BLOCKED: SimpleOS in-guest GPU offload is deferred past 1.0.0 (PR 13205, owner 2026-12-01) and needs a host-GPU protocol design first. Owner lane: unassigned, post-1.0.0

Blocked: no host-GPU protocol; deferred post-1.0.0.

## 518

BLOCKED: on-device Vulkan window present cannot be exercised on this host: neither ICD advertises a window-system surface extension (no VK_KHR_xlib_surface or VK_KHR_xcb_surface). Owner lane: unassigned, needs a host with a Vulkan window surface

Record: `doc/08_tracking/bug/vulkan_window_present_panics_without_xlib_surface_2026-12-01.md`.

Blocked: no Vulkan window-system surface extension on this host.

## 519

Engine2D.create_vulkan_window_present aborts the process with rc 134 (ash panic on the winit thread) instead of returning Err when the Xlib surface extension is not enabled. Owner lane: work/gpu-small-fixes-20261201

Record: `doc/08_tracking/bug/vulkan_window_present_panics_without_xlib_surface_2026-12-01.md`.

## 520

BLOCKED: self-hosted Stage 4 toolchain with GPU provider DSOs (about 20 h, up to 48 GB RSS) needs owner scheduling before GPU numbers can be claimed for compiled Simple. Owner lane: unassigned

Blocked: needs owner scheduling of a 20 h / 48 GB run.

## 521

Interpreter GPU perf specs run 2.1-2.4x slower in absolute time than the committed 2026-11-30 budget comments record. Owner lane: unassigned, needs owner scheduling

Record: `doc/08_tracking/bug/interp_gpu_perf_specs_2x_slower_absolute_2026-12-01.md`.

## 522

Native lane (native-build) has no array release: reading an array field off a struct copies the array and never frees it. Owner lane: unassigned, compiler or seed JIT, needs owner scheduling

Record: `doc/08_tracking/bug/2026-11-24_native_struct_array_field_read_leaks_copy.md`.

## 523

build-seed.shs --check reports FRESH by source revision only and ignores the recorded seed-features file, so a seed built without vulkan,cuda is reported fresh. Owner lane: work/gpu-small-fixes-20261201

## 524

draw_ir_adv_native_optional_contract_spec.spl pins source text that is absent on release/1.0.0 and fails before any change; replace it with a behavioural assertion. Owner lane: work/gpu-small-fixes-20261201

## 525

The CUDA readback checksum in Simple is 65-79% of a cuda frame and CudaBackend.read_pixels() computes it then drops it; read_pixels must skip it. Owner lane: work/gpu-small-fixes-20261201

## 526

backend_cuda_text_fallback_spec.spl fails on release/1.0.0 before any change (0 of 2): an uninitialized CudaBackend with only mirror.init() returns no pixels from read_pixels because w and h stay 0, so the spec setup or the mirror fallback must be fixed. Owner lane: unassigned

## Further evidence

- 511: replan doc § 4K steady state (+300-500 MB RSS per frame at 3840x2160);
  `doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.
- 512: replan doc § Known flake / host facts.
- 515, 516: PR #13286 (auto lane, merged 2026-12-01), `doc/10_metrics/ui/gpu_offload/auto_lane_before_after_2026-12-01.md`.
- 517: `doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`.
- 519: fix site is the seed runtime — `Surface::new_xlib` must check that the
  extension was enabled before calling ash (the panic is non-unwinding on the
  winit event-loop thread).
- 524: `test/01_unit/lib/gpu/engine2d/draw_ir_adv_native_optional_contract_spec.spl`.
- 525: `doc/10_metrics/ui/gpu_offload/cuda_2d_frame_split_2026-12-01.md`.
- 515 (still open): no unpinned one-shot CLI entry at 1280x720 or above was
  found in `src/app` on 2026-12-01. Callers of the unpinned resolvers and
  their class: `ide --gui-frame-once` (GUI workload, already software via
  #13286); `wm_showcase/session.spl` provenance probe (deliberately `auto`,
  it reports what the product lane serves); `wm_compare/emulated_capture.spl`
  `capture_simple_web_emulated` (deliberately the product `auto` lane, its
  sibling capture is pinned software); `wm_compare/site_corpus_compat.spl`
  (renders a corpus in one process, the start is repaid); `simple_web_server`
  SSR (`ssr_backend: "auto"`, long-lived server); `ui.browser --backend auto`
  (interactive window). The other `--backend auto` flags (`ui.render`, the
  CLI JIT backend) are not Engine2D lanes. The replan (line 193) names
  "`web_render_pixel_backend.spl` callers": those are the compositor and
  desktop shell (retained), the interactive `ui.browser` window, the
  `wm_full_stack_demo` example, and `check-web-baremetal-size-audit.shs` at
  64x48 (below the GPU band, already software). None renders one frame at
  1280x720 or above and exits. Needs the owner to name the intended entries,
  or close as nothing to pin.
- 516 (still open): not a pure ordering change. The order is
  `backend_default_priority_order()` -> `renderer_priority_order()`, which a
  build-variant overlay may override; its docstring keeps CUDA before Vulkan
  deliberately for compute-heavy offload; six specs reference it and
  `gc_sync_mut` has a twin. Nothing was measured off Linux and this host
  cannot exercise the affected platforms (Windows is the only one with both
  lanes; macOS picks metal first). Needs a measurement on a non-Linux
  CUDA+Vulkan host or an owner ruling.
- 519 (closed, fixed in source, effective after a seed redeploy):
  `VulkanInstance` records its enabled extensions; `Surface::new_xlib` and
  the winit window path (`ash_window::create_surface`) return
  `Err("Feature not supported: VK_KHR_xlib_surface was not enabled by this
  Vulkan instance")` instead of aborting. Repro rc 134 on the deployed seed,
  rc 0 with the Err on a staged seed (nvidia and lavapipe ICDs). The
  external-window entry goes through the same guarded `Surface::new_xlib`
  but was not run.
- 523 (closed): `build-seed.shs --check` compares `<dest>.seed-features`
  with `SEED_FEATURES` (order-insensitive); a plain `--check` on a
  `vulkan,cuda` seed now reports STALE.
- 524 (closed): the spec drives the real function with and without evidence.
- 525 (closed): `read_pixels()` skips the checksum; the attested
  `read_pixels_with_source()` keeps it. JIT, 1280x720, `Engine2D.read_pixels()`
  on the cuda lane, 8 alternating runs each (seed `db800f2d82523104`):
  median 25.4 ms before, 8.0 ms after.
- 526: found while running 525's related specs; identical on the unpatched
  tree.

## Closed 2026-12-03 (R1/R4 of the Fable replan)

- 513: fixed by #13303 (font-atlas face switch moves a holder, not a 4 MB copy);
  bug record already says fixed 2026-12-01.
- 516: applied. `engine2d_auto_probe_order_for_platform` now probes vulkan
  before cuda on every hosted non-Linux platform (Linux keeps the auto-lane
  rule). `renderer_priority_order()` and its overlay are unchanged. Spec:
  `test/01_unit/lib/gc_async_mut/gpu/engine2d/auto_probe_order_spec.spl`
  (red before, green after); `host_bug_a07_baremetal_backend_probe_spec.spl`
  updated to the new non-Linux order. No perf claim off Linux.
- 526: spec-setup defect, not a product defect. The spec initialised only the
  inner mirror, so `CudaBackend.w/h/mirror_initialized` stayed 0/false and the
  backend (correctly) refused the host path. The spec now sets them and asserts
  the cpu-fallback census entry and the drawn pixels. 0/2 -> 2/2.
- New rows: 796 (vulkan first-frame 96 px flake), 797 (seed module top-level
  loop skipped with `fn main`), 798 (NVMe host-driver QEMU lane, blocked).
