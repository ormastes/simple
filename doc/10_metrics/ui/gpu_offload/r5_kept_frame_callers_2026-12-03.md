# R5: product callers release the frame they replace (2026-12-03)

Bug: `doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.
What is left: `doc/08_tracking/bug/host_compositor_draw_ir_frame_residue_2026-12-03.md`.

Binary for every number: `~/.cache/seed-r5-pinned/simple`, sha256
`a02ac5abb6f2b5db…`, seed rev `04c67a0a3cd` (features `vulkan,cuda`), pinned
for the whole run. This seed does **not** contain #13847 (JIT frees
literal-created fields and factory results). Both specs were then repeated
on the seed deployed during the run, which does: sha256 `35d215c0376238f3…`,
rev `e9597cf0662` (the #13847 merge); see "Seed with #13847".
Tree `0f65e24c020` plus this change. `SIMPLE_JIT_SPEC_ENTRY=1 simple run`,
12G cgroup, NVIDIA ICD, GB10. Load 7.7-10.2 during the timing runs.

## Callers changed

| caller | what it kept | now |
|---|---|---|
| `HostCompositor._taskbar_render_input` (`src/os/compositor/host_compositor_core.spl`) | one GUI-session content frame per GUI window per frame | released when the next render input is built; deferred while the GPU surface owner retains a resource snapshot |
| `HostCompositor._render_frame_engine2d_attempt` (same file) | the Draw IR executor's result frame (one desktop frame) | released after blit and present |
| IDE native host loop and HTTP handler (`src/app/ide/gui_native_host.spl`) | the `last_frame` each input replaced | released through `ide_native_host_adopt` |
| Office native host loop and HTTP handler (`src/app/office/gui_native_host.spl`) | the `last_frame` each input replaced | released through `office_native_host_adopt` |

The pure `ide_native_*` / `office_native_*` functions do not release: specs
apply them to one state more than once.

## Array capacity per frame, 50 frames, KB

Red is the same spec on the tree without the release; 0 px on every run.

| spec, lane | frame | red | green | `SIMPLE_MEM_HARDEN=1` | `SIMPLE_ARRAY_FREE_QUARANTINE=1` |
|---|---|---|---|---|---|
| host, direct `render_frame` | 2,146 | 2,362 | 216 | 216, rc 0 | 216, rc 0 |
| host, Draw IR software executor | 2,146 (desktop 8,000) | 20,345 | 10,199 | 10,199, rc 0 | 10,199, rc 0 |
| host, Draw IR Vulkan executor | 2,146 (desktop 8,000) | 12,422 | 2,277 (2,606 in 2 unchecked runs) | 2,277, rc 0 | 2,277, rc 0 |
| native host, IDE 960x600 | 4,500 | 4,847 | 347 | 347, rc 0 | 347, rc 0 |
| native host, Office (Word) 960x600 | 4,500 | 9,085 | 4,585 | 4,585, rc 0 | 4,585, rc 0 |

- Specs: `test/05_perf/memory/host_compositor_gui_frame_memory_spec.spl`,
  `test/05_perf/memory/native_host_frame_replace_memory_spec.spl`.
- **Flat: the direct host lane and the IDE host.** Not flat: both Draw IR
  lanes (a clipped copy of the content image per frame; on software also one
  desktop frame at the executor's mirror seed) and Office (one engine created
  and shut down per frame, todo 611 (a)). Those are not frames a caller keeps;
  they are recorded in the residue bug and the spec bounds them.
- No exit 86 on any hardened run. Quarantine runs quarantined 41,459 and
  14,511 arrays and read none of them.
- The hardened Vulkan run logged one failed `vkCreateDevice` attempt (row
  801) and still rendered 50 frames at 0 px. The host spec does not assert
  the readback source, so that run is not proof of a device frame.

## 4K scene2d, Vulkan against software, by what the caller does with the frame

`test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl`, 3840x2160, 12 timed frames
after 3 warm, one lane per process, pairs alternated (Vulkan first, software
first, Vulkan first), GPU perf lock held per pair. The engine code is the
same in every row: this change does not touch the scene2d path. The rows
differ only in the holder. Median / p95 ms; 0 px and `device_readback` on
every Vulkan run.

| holder | pair 1 (V ; S) | pair 2 (V ; S) | pair 3 (V ; S) | Vulkan <= software | capacity KB per frame (V ; S) |
|---|---|---|---|---|---|
| keeps every frame (`SWEEP_KEEP=1`, what R2 measured) | 79.7/157 ; 164/228 | 141/200 ; 143/250 | 119/154 ; 146/193 | 3 of 3 | 64,882 ; 69,026 |
| keeps the latest, releases the one it replaces (`SWEEP_KEEP=prev`, new) | 25.4/193 ; 48.6/197 | 25.5/146 ; 46.4/187 | 27.0/128 ; 46.6/149 | 3 of 3 | 5,482 ; 9,626 |
| releases every frame | 24.5/25.8 ; 48.1/59.9 | 24.4/24.9 ; 47.3/50.6 | 24.8/26.6 ; 45.1/46.1 | 3 of 3 | 82 ; 4,226 |

- A caller that releases the frame it replaces runs at the released-frame
  median (25-27 ms against 46-49 ms) and does not grow: its 5,482 KB per
  frame is the one held frame (64,800 KB) spread over 12 frames plus the
  released-frame 82.
- Its p95 (128-197 ms on both lanes) is one slow frame per run, the maximum.
  Which frame it is was not recorded.
- The keep-every-frame row cannot be changed by a caller: it is one fresh
  65 MB mapping per frame by definition. It met "Vulkan <= software" in 3 of
  3 pairs here, by 1 % in pair 2. R2 saw 7 of 9 with the same binary, so this
  is three more samples of a bimodal cell, not a fix.
- Software keeps 4,226 KB per frame with every frame released (the software
  engine's own residue).

## Seed with #13847

Seed sha256 `35d215c0376238f3…`, rev `e9597cf0662`. Both specs, plain,
`SIMPLE_MEM_HARDEN=1` and `SIMPLE_ARRAY_FREE_QUARANTINE=1`: rc 0 on all six
runs, 0 px, no exit 86, and the same capacity per frame as on `a02ac5ab`
(216 / 10,199 / 2,277 for the host lanes, 347 / 4,585 for IDE / Office).
So #13847 does not free any array this change releases, and it does not
remove the Office or Draw IR residue. The 4K timing table was not repeated
on this seed.

## Review follow-up (same day)

- **Releases are gated by backend.** `engine2d_readback_pixels_are_callers`
  (`engine2d/backend.spl`) admits software, cpu and vulkan, the backends run
  here under quarantine. DirectX returns its `native_cached_pixels` field
  from a readback, so an ungated release would free the backend's cache;
  metal, cuda, cuda_vulkan and opencl were not run. On those the hosts keep
  the frame as before.
- **The Vulkan lane is now checked per frame**: the GUI content receipt must
  be `vulkan` + `device_readback` with no fallback (0 of 50 frames off lane,
  2,277 KB). The earlier 2,606 runs did not check this.
- **Window damage only** (`host_compositor_gui_window_damage_memory_spec.spl`,
  no forced full-screen damage): direct 216, Draw IR software 10,209-10,211,
  0 px. It is a separate file because five lanes in one process exceed the
  12G cgroup under quarantine (rc 137, OOM kill in the journal, not a fault).
- With the gate, on seed `35d215c0`: both host specs and the native spec,
  plain, hardened and quarantined, rc 0 on all nine runs, same numbers.
- Existing specs under quarantine on `35d215c0`:
  `gui_content_retained_engine_spec` 5 of 5 (two windows, resize, close),
  `simpleos_compositor_gui_frame_memory_spec` 1 of 1.
- `ide_office_native_gui_spec` could not be used as a check: it fails to
  compile on both seeds (`E1003` in `src/lib/common/crypto/sha1.spl`,
  `_sha1_load_be_word`), a file this change does not touch.

## Not covered

- The 4K timing table on the #13847 seed.
- Caret Suite native host, browser shell, SimpleOS `DesktopShell`, the
  host-GPU daemon and the `[i64]` present copy: audited, not changed, reasons
  in the residue bug.
- The Vulkan window-present path of `HostCompositor` (row 518 blocks a real
  window here): the deferral while the surface owner retains resources is
  read from the code, not run.
- Compiled Simple: every number is the seed JIT.
- Raw logs: scratchpad of the measuring session (not committed).
