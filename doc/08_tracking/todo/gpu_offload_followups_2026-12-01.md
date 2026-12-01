# TODO: GPU offload follow-ups after the 2026-12-01 replan

Owner order (2026-12-01): every open GPU offload follow-up is tracked here and
in `todo_db.sdn` (rows 511-525), lands on `release/1.0.0`, and is fixed. Plan
of record: [gpu_offload_replan_for_fable_2026-12-01.md](../../03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md).

Each section repeats its row description verbatim so
`scripts/check/sync-tracking-db-status.shs` can find it. A row is closed only
by the PR that fixes it, with the evidence named there.

## 511

GPU frame memory per frame: GPU lanes still grow host RSS per frame at large sizes; bound the per-frame allocation. Owner lane: work/gpu-frame-memory-20261201

Record: `doc/08_tracking/bug/web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`.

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
