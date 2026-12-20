# Engine2D Font Offload Feature Expert

## Role

Own feature-specific process knowledge for Engine2D's **configured-font
execution** lane: how a `FontRenderConfig` picks a backend, how the attempt
ledger is built, and which routing invariants are load-bearing. This is the
routing layer — glyph outline decode and rasterization belong to
[vector fonts](../vector_fonts/skill.md).

The recurring failure mode here is not a wrong pixel; it is a **silently empty**
one: a backend that is attached but has no framebuffer accepts every dispatch,
returns empty readback, and reports nothing wrong. This entry keeps the
distinguishing rules in one place.

## Pipeline Links

- [verify skill](../../../../.claude/skills/verify/SKILL.md)
- [impl skill](../../../../.claude/skills/impl/SKILL.md)

## Feature Links

- Routing + ledger: [src/lib/gc_async_mut/gpu/engine2d/engine.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/engine.spl)
  (`_vulkan_primitive_target` L409-439, `_draw_font_batch_staged` L1607-1720,
  `font_execution_attempts` L344).
- Preference order + alias folding: [src/lib/nogc_async_mut/gpu/engine2d/backend_lane.spl](../../../../src/lib/nogc_async_mut/gpu/engine2d/backend_lane.spl)
  (`_engine2d_backend_canonical_name` L86, `engine2d_backend_lane_full_preference_order` L80).
- Guide: [doc/07_guide/ui/engine2d_font_offload_fallback.md](../../../07_guide/ui/engine2d_font_offload_fallback.md)

## Rules that have already cost a bug

**1. Primitive routing and font offload are different mechanisms.** Primitive
routing is a five-arm chain that picks *one* backend. Font offload *tries* each
candidate and judges it by whether it consumed the batch
(`quad_index == batch.quads.len()`). Do not reason about one from the other.

**2. Only Vulkan needs an `.initialized` guard, and there is a reason.** It is
the only arm where `self.backend` can diverge from a non-nil sibling field —
`_poison_vulkan_font_surface` (L391) swaps `self.backend` deliberately, and
tests attach a bare `VulkanBackend.create()`. The virtio-gpu and baremetal
create paths pass the *same object* as both `backend:` and the sibling field;
the cuda arm is gated on `selected_backend_name`, set only where `init()`
already succeeded. Before adding a guard to another arm, prove the divergence is
reachable from a real construction path — as of 2026-08-16 it is not.

**3. Do not replace that guard with `backend_probe_initialized`.** It takes a
`BackendProbeResult`, not a backend instance; `VulkanBackend.initialized` is a
plain `bool` field. The substitution does not compile. The import at
`engine.spl:57` serves the strict-create paths.

**4. The preference order is all-lowercase, and canonicalization depends on it.**
`_engine2d_backend_canonical_name` does `.trim().lower()` before folding
aliases. A capitalized entry in the order list silently stops matching.

**5. A ledger that does not end in a success entry means the batch was dropped**,
not offloaded elsewhere. `cpu:success` is the documented last resort.

## Known open items

- **rocm `self.backend` hijack.** `engine.spl` L1700-1701, L1941-1942,
  L2006-2007 do `if rocm.initialized: self.backend = rocm` on an engine whose
  `selected_backend_name` is something else; the cuda arm gates on the name
  instead. Asymmetric, currently unreachable, recorded not patched.

## Verification

| Level | Spec | Status |
|---|---|---|
| Unit, in-process | `test/01_unit/lib/gpu/engine2d/font_runtime_config_spec.spl` | live |
| Unit, uninitialized Vulkan | `test/01_unit/lib/gc_async_mut/gpu/engine2d/engine_vulkan_font_route_spec.spl:73-92` | live |
| System, native binary | `test/03_system/lib/gpu/engine2d/engine2d_font_offload_fallback_system_spec.spl` | **fail-closed, unexecuted** |

The system lane requires an admitted pure-Simple runtime
(`SIMPLE_QUALIFIED_RUNTIME`) and **fails rather than skips** without one. As of
2026-08-16 no such runtime exists on the reference machine — see
[the lane plan](../../../03_plan/sys_test/engine2d_font_offload_fallback_system_lane.md)
and `.spipe/stage3-segfault-fix/`.

**Never accept Rust-seed output as evidence for this feature.** The seed
self-identifies in its `--version` banner; the admission gate rejects it.

## Lane History

- 2026-08-16 — `b10f1b4309c` reviewed and found sound. It repairs a call to
  `backend_canonical_name`, a symbol defined and imported **nowhere** in
  `backend_lane.spl` (that file has no `use` lines at all), so the old L129 call
  site could never have resolved. Route audit concluded the `.initialized` guard
  needs no sibling changes. Lane state:
  `.spipe/restart12_engine2d_font_seed_review/state.md`.

**Instantiation from `engine.spl` is REACHABLE — resolved 2026-09-05.**
An earlier revision of this file said the opposite; it was wrong and is
corrected here. `backend_metal_font_spec`'s "wires the typed Metal font backend
only into native Metal constructors" scenario asserted the literal string
`metal_backend: metal, w: width`, which appears nowhere in `engine.spl` and
never did. The spec was stale, not the wiring. The real construction path:
`create_with_backend_fast`, `create_requested_backend` and
`create_shared_metal_surface` each call `MetalBackend.create()` and then write
`metal_backend: Some(metal), opencl_backend: nil,` (three occurrences), and
`MetalBackend.create()` sets the typed `font: MetalFontBackendState` field
itself. So the Metal font path is constructed every time a native metal backend
is created. The `"metal-on-vulkan"` compatibility lane uses `VulkanBackend` and
never sets `metal_backend`, which is why the spec's second assertion was always
correct. The stale assertion now names the actual fragment and passes.

What remains unproven is narrower and still true: **no Metal device has
executed the packed path.** The parity spec proves the packer and the frame
contract without a device, and this host has no Metal-featured binary. Do not
read a green parity run as evidence the GPU produced correct pixels.

## Atlas continuity is PER OWNER, not per global generation (2026-09-12, F22)

`FontRenderBatch.atlas_generation` is one **global** counter, bumped by every
atlas owner. Any backend rule of the form `batch.atlas_generation ==
host_generation + 1` therefore cannot hold on a page where two font identities
interleave, and forces a full 1,048,576-pixel repack per switch. Use
`FontRenderBatch.atlas_owner_sequence` (added in `font_types.spl`) instead; the
decision itself lives in the device-free free function
`vulkan_font_mirror_continuity` (`backend_vulkan_helpers.spl`), which returns
FULL / INCREMENTAL / **ALREADY_TRUTH** — the last for a returning owner whose
glyphs are all cached, which emits no dirty cells and whose mirror is already
exact.

**The trap that makes the sequence alone unsound:** `Engine2D` keeps ONE
`FontRenderer` and ONE atlas, and a face switch used to `_reset_font_atlas`,
i.e. WIPE it. A per-owner sequence without the matching producer-side park lets
`can_increment` fire against a mirror holding the owner's pre-wipe pixels while
the truth is a freshly re-rasterised atlas — `SIMPLE_VK_FONT_SELFCHECK=1` goes
red. The two halves must land together: `FontAtlasPark` + `_switch_font_atlas`
in `font_renderer.spl`, and the sequence in `font_types.spl`.

Second trap: several staging paths insert a glyph and then abort with
`valid: false` before the `dirty.len() > 0` bump, so the atlas can move without
the sequence moving. `atlas_unpublished_mutation` makes `_stage_batch` publish
`-1` (no continuity claim) until a dirty batch names the cells.

Controls: `SIMPLE_FONT_ATLAS_PARK=0` (producer park off),
`SIMPLE_VK_FONT_PER_OWNER_MIRROR=0` (consumer mirrors off). Record:
`doc/08_tracking/bug/vulkan_font_atlas_shared_mirror_repacks_2026-09-12.md`.

## Atlas pixels live in a holder; a face switch moves a reference (2026-12-01)

`FontRenderer.atlas_live: FontAtlasPixels` (a class) holds the active owner's
1024x1024 `u32` atlas, and each `FontAtlasPark.live` holds a parked one. A
switch stores a holder reference. Before, `self.atlas_pixels = park.pixels`
was a field-to-field array store: the seed JIT lowers that to a whole-array
`rt_array_copy` (4 MB, 0.6-1.7 ms per switch, the replaced value never freed;
~16.8 MB of array capacity per two-face web frame).

JIT array-copy rules measured for this (seed `db800f2d82523104`):

- class-reference field store (`self.live = park.live`): no copy;
- struct literal from a nested field (`Batch(pixels: self.atlas_live.pixels)`):
  no copy;
- take-off through a NESTED place (`var a = self.atlas_live.pixels;
  self.atlas_live.pixels = []; ...; self.atlas_live.pixels = a`): copies the
  whole array per call. The same take-off on `self.pixels` inside the
  holder's own method does not. So glyph rows are written by
  `FontAtlasPixels.write_glyph_rows`.

Invariant: a holder belongs to one owner. Parking hands it to the park; the
active owner then takes a new holder (`_reset_font_atlas`) or the restored one,
whose park leaves the list. Pinned by
`test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_switch_no_copy_jit_spec.spl`.
Record: `doc/08_tracking/bug/font_atlas_restore_copies_atlas_per_face_switch_2026-12-01.md`.

## Packed params: the LCD trailer tables are cached bytes (2026-11-30, lane A3)

`font_packed_params` was ~8 ms per batch interpreted. Split with temporary
buckets (html.html 900x760, 4 frames, 108 batches): LCD trailer 589 ms, glyph
records 149 ms, LCD-cell scan 48 ms. The trailer re-serialised each colour's
768-word s32 table through `_vulkan_font_pack_i32_le` on every batch of every
frame (~3.6 ms per table; one native `[u8].extend` of the same bytes is ~32 us).
`_vulkan_font_lcd_table_bytes` now keeps the serialised bytes per colour
(bounded at `VULKAN_FONT_LCD_TABLE_CACHE_COLORS`, restarts past it; never stale
because `engine2d_lcd_s32_tables` is a pure function of the colour) and the
packer appends them. `vulkan_font_lcd_table_serialization_count()` is the
spec-visible counter. A whole-batch packed cache was NOT added: batches are
rebuilt every frame, no O(1) content identity covers quads + atlas generation,
and a content key costs as much as the packing it would skip.
Pins: `vulkan_font_lcd_packed_params_spec.spl` (across-frames rows),
`vulkan_font_lcd_trailer_cache_pixel_parity_spec.spl` (cold + warm frame ==
cpu_simd, zero warm serialisations). Next bucket in `font_composite`: the
O(n^2) `vulkan_font_partition_quads` + `vulkan_font_chain_ids` /
`vulkan_font_lcd_color_count` in `composite_font_batch` (~475 ms / 4 frames).

## CUDA LCD text on the device (2026-11-30, lane W4)

- LCD batches on a selected `cuda` surface go to `CudaBackend.draw_font_batch_ordered`
  (`backend_cuda_lcd.spl`): one block walks the quads in painter order with the
  CPU lane's rules (surface clip, LCD cell + opaque-destination gate, gray
  subrect + color.spl `blend()`, writes inside the clip). One quad upload, one
  launch, no sync; s32 tables resident per colour. CUDA C source sits in the
  file header; regenerate the PTX with nvcc `--ptx -arch=compute_75`.
- Trap: the device atlas cache identity needs a non-empty artifact name.
  `_upload_font_atlas` used `session.font_module_identity`, which is empty when
  only the LCD module is loaded, so every upload refused. `_upload_font_atlas_for`
  takes the kernel's own identity.
- Trap: `_read_u32_pixels_from_host` was one interpreted FFI call per pixel,
  1.3 s per 520x340 readback, which dwarfed every device op. It is now one
  `rt_u32s_from_raw`. `cuda_timing_table()` shows the per-op host time.
- Evidence: `gpu_offload_web_cuda_device_spec` asserts 0 region readbacks per
  frame (was 180-565) and 0 px vs software.
- Trap: the SFNT run cache (`_e2d_sfnt_run_cache`, engine.spl) is a FIFO of
  256 runs (64 until 2026-12-03). A frame that draws more distinct runs than
  the cap replaces the whole cache every frame: every run is rasterized again
  and, on the seed JIT, each miss leaks. The IDE draws 8 + 2 runs per visible
  line, so 64 thrashed above ~28 lines: 4K cost 530 ms and 89 MB per frame
  from this alone. An evicted bitmap is not freed (callers may hold it), so a
  view past 256 runs still leaks.
- Trap: on the `software` backend (not `cpu`) text blends go through
  `emu_draw_image_blend`, which allocates a region read and a result per run;
  both are released there. `cpu` takes the native blend and never reaches it.
- IDE frames: render through `IdeGuiFrameEngine` (one retained engine per
  window). `ide_render_gui_frame` is the one-shot oracle. Spec:
  `test/05_perf/gui/ide_retained_engine_frame_leak_spec.spl`.
- One-shot engines: `Engine2D.shutdown` gives back a software/cpu
  framebuffer the engine alone holds
  (`SoftwareBackend.release_private_framebuffer`, todo 611). Rules: hand the
  array itself out only through `lend_framebuffer` (it disables the release
  for that surface); plain `SoftwareBackend.shutdown()` never frees, because
  other holders store their own arrays into the public `buf`; the damage
  mirror and Vulkan `host_buf` are not released. Ownership table:
  `doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md`.
  Spec: `test/05_perf/graphics_2d/engine2d_shutdown_framebuffer_release_spec.spl`
  (run it with `SIMPLE_ARRAY_FREE_QUARANTINE=1` too).
- Trap: a spec not written for the JIT can pin interpreter behaviour.
  `engine_software_lane_contract_spec.spl` pins `software_backend` as a
  detached copy; under `SIMPLE_JIT_SPEC_ENTRY=1` it is one object and that
  example fails on release/1.0.0 as well.
