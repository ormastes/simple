# Feature Expert — Engine2D ↔ C Vulkan parity (perf matrix + bit-level diff)

## Role

Own process knowledge for comparing Simple's Engine2D 2D lane against an
equivalent C Vulkan program: per-primitive performance, and pixel output
compared byte for byte. This is a measurement harness, not a renderer.

## Pipeline Links

- Plan: `doc/03_plan/ui/engine2d_vulkan_showcase_parity_plan.md`
- NFR: `doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md`
- Research: `doc/01_research/local/2d_rendering_perf_dma_alignment_soa_async.md`
- Bug: `doc/08_tracking/bug/emu_shape_decomposition_emits_one_gpu_dispatch_per_pixel_2026-09-03.md`
- Harness: `test/05_perf/bench/vulkan_2d_c/`

## Gates

| Gate | Question it answers |
|---|---|
| `scripts/check/check-vulkan-2d-c-compare.shs` | throughput ratio vs C |
| `scripts/check/check-vulkan-2d-bit-diff.shs` | do Simple and C produce the SAME PIXELS |
| `scripts/check/check-engine2d-backend-parity.shs` | do Simple's cpu and vulkan backends agree |
| `bin/simple lint --gpu-2d-perf` | the two known per-frame cost shapes (G2DP001/G2DP002) |

## Load-bearing facts

1. **Only 13 of 34 vulkan-backend primitives run on the GPU.** 16 delegate to
   shared `emu_*` CPU code, 5 force a device→host round trip per call. The
   backend NAME describes the lane, not the work. `draw_circle_filled` is GPU
   while `draw_circle` is CPU.
2. **`emu_*` outlines emit one GPU dispatch PER PIXEL** — they decompose into
   1x1 `draw_rect_filled`, which is a memory write on cpu and a compute
   dispatch on vulkan. This is the root cause of the 26-144x cpu-vs-vulkan gap,
   not the shape maths. Span-form (one rect per row) is the fix; it is what
   `emu_draw_circle_filled` already does and why filled shapes are ~25x while
   outlines are ~144x.
3. **Both legs MUST load `test/05_perf/bench/vulkan_2d_c/scenes.txt`.** When each generated
   its own rect set they rendered different pictures (60.1% vs 63.9% coverage)
   and no pixel comparison meant anything. Never re-derive the set per
   language: C's u64 xorshift and Simple's i64 sign-masked variant diverge
   silently.
4. **The parity gate cannot validate an `emu_*` rewrite.** Both backends share
   that code, so both change together and the diff still passes. Capture a
   pre-change framebuffer as a GOLDEN and compare after.
5. **A stride-fold checksum is not a pixel diff.** The bench's `checksum` folds
   every 4096th pixel and self-cancels to 0 over an even frame count. Use the
   bit-diff gate.

## Traps that have cost time

- `SIMPLE_FORCE_INTERPRETER` **does not exist**. A probe that "forced the
  interpreter" ran JIT. Force a real fallback (e.g. trip the field-inference
  gap) and confirm via the `falling back to interpreter` line.
- Measure before naming a cause. Four hypotheses for the big costs (staging
  allocation, per-frame array allocation, `_pixels_to_bytes` upload, native
  `rt_array_copy`) were each plausible and each disproved by measurement; the
  `rt_array_copy` one was a 4x REGRESSION when applied.
- Separate FIRST-CALL from steady-state cost. `draw_rect_blend` measures
  ~330 ms on call 1 and 4.1 ms on call 2.
- The Simple leg intermittently SIGBUSes under MoltenVK. Retry with a bounded
  loop and REPORT the attempt count; never smooth it away silently.
- Machine swing is ~36%, wider than the ±20% the NFR used to claim. Report
  ranges from same-run pairs, not a best run.
- `runtime-init` on NVIDIA GB10 is `vkCreateDevice` returning
  `VK_ERROR_INITIALIZATION_FAILED` under GPU contention (4 concurrent spec
  processes: 11 of 32 fail; 2 concurrent or serial: 0; llvmpipe: 0). The seed
  retries it with a 750 ms bound and logs each attempt; `init_error` now
  carries the step + VkResult. Run device-backed specs serially. Needs a seed
  built after 2026-11-13. The compiled runtime (ash,
  `runtime/src/vulkan/device.rs`) has the same retry and text through the ONE
  shared helper `runtime/src/vulkan_create_device_retry.rs` (probe under spec
  contention: 11 and 25 of 32 failed before, 2 and 0 of 32 after). Trap: the
  Linux seed links the runtime WITHOUT the `vulkan` feature, so a plain
  `simple file.spl` calling `rt_vulkan_init` gets the feature-disabled stub -
  measure that lane with a `--features vulkan` runtime binary. There is no C
  device-creation lane (`runtime_dynload.c` only forwards). See
  `doc/08_tracking/bug/vulkan_runtime_init_nvidia_create_device_contention_2026-11-13.md`.

## Cross-reference — 2026-09-06 GPU/2D honesty sweep

Vulkan's five-way readback provenance (`backend_vulkan.spl:1468-1519`:
`completion_unknown` / `readback_failed` / `cpu_fallback` / `device_readback` /
`host_cache_after_device_copy`, all five emitted in one readback body) is the repo's reference for an honest provenance
ladder; DirectX's Linux lane was stamping `device_readback` for CPU pixels until
PR #410. Full findings, plus the two unpinned `vulkan_session.spl` seams
(`create_command_buffer()` has no session guard; `_cleanup()`'s zeroing is
vacuous, not a leak) and the self-mocking-spec hazard class, live in
[engine2d_font_offload](../engine2d_font_offload/skill.md) § 2026-09-06.

- 2026-11-04: `metal-on-vulkan` (alias `metal_on_vulkan`) is an explicit, probe-disclosed VulkanBackend lane like `directx-on-vulkan`; strict `metal` stays macOS-only. Spec: test/02_integration/rendering/metal_on_vulkan_backend_spec.spl.

## Text in render checks must be pixel-sharp (owner rule, 2026-11-15)

Render checks and perf rows draw text at 1:1 or sharper: the 7 px bitmap face
at **scale 1** (one font pixel = one device pixel; `font_size` 7..13, since
`text_metrics` uses `scale = font_size / 7`), or the vector face at a >= 300
dpi target (device scale >= 3.125). A bitmap face at scale 2x/3x is the
forbidden case, never to pass a test or flatter a perf number, and both sides
of a comparison use the same font at the same size.

- Routing trap: `Engine2D.draw_text`/`draw_text_bg` use the vector face only
  after `load_font` (`has_sffi_ttf()`); otherwise they use the bitmap face at
  `font_size / 7`. A spec that "draws at 16" without `load_font` is a scale-2
  bitmap. `draw_text_with_advances` always uses the vector face.
- At scale 1 `draw_text_bg` is exact: `'A'` reads back `.###.` / `#...#` x2 /
  `#####` / `#...#` x3, identical on `cpu` and `software`, with no in-between
  values. The old "per-pixel AA" row asserted the bilinear blur that only
  scale 2 produces.
- AA coverage lives in the vector-face high-dpi row: Liberation Sans, "Ab" at
  50 px (16 CSS px x 3.125) on a 96x64 surface, fg white / bg black -> 333
  intermediate-red pixels, cpu == software == vulkan (llvmpipe) byte for byte
  (`draw_text_bg_spec`, 2026-11-15).
- Scale-1 atlas numbers: `"Vulkan Text 42"` is 70x7, 145 ink pixels (atlas
  composite == CPU raster); atlas 475x7 (95 cells x 5 px); identity
  `engine2d-bitmap-5x7-scale1`; `'A'` at `atlas_x` 165.
- Moved to scale 1 (2026-11-15): the perf spec + bitmap probe bitmap rows (size 7;
  probe p50 3,143,803 ns, checksum 772523490; pass both as
  `SIMPLE_2D_BITMAP_BASELINE_NS`/`_CHECKSUM`) and the `feature_showcase` text
  tier (parity gate PASS, 38 primitives, cpu == vulkan). The gate hardcodes the
  seed at `src/compiler_rust/target/vulkan/release/simple` and reads
  `VK_ICD_FILENAMES` (default MoltenVK); on Linux, symlink the seed and pass lvp.
- Perf-spec trap: `load_font_bytes` is the registry (provenance) lane and
  rejects any non-registry blob with identity "", so a fixture must be written to
  disk and loaded with `load_font` (unmanaged lane). Since 11-09 that rejection
  had zeroed every row of the perf spec.
- Product defaults that scale the
  bitmap face up: `src/os/compositor/compositor_engine2d.spl:1179`
  (`draw_text_bg(..., 16)`), Draw IR text with no advances at CSS sizes >= 14
  when no TTF is loaded. Vector-face rows at 1x (Draw IR, clip parity) are
  neither 300 dpi nor scale-1 bitmap; that reading needs an owner call.

## Typed upload + native readback are the default (2026-11-30)

- Font-atlas and image uploads go through `rt_vulkan_copy_to_buffer_u32`, and
  the surface readback goes through `rt_vulkan_readback_u32_array`, by default.
  A/B controls: `SIMPLE_VK_FONT_UPLOAD=bytes`, `SIMPLE_VK_IMAGE_UPLOAD=bytes`,
  `SIMPLE_VK_READBACK=loop`. The RECT upload is still opt-in (`=u32`).
- Measured on web_catalog/html.html at 900x760, interim seed `f43f68c218e`, interpreter:
  - warm vulkan p50 went from 7428 ms to 2645 ms;
  - the cold frame went from about 35 s to about 10.5 s;
  - the frame is byte-identical.
- Trap: the full font-atlas repacks (5.5 s each) were all in the COLD frame.
  About 3.7 s of each warm frame was the interpreted readback unpack, which no
  `SIMPLE_VK_TIMING` bucket covers. Do not attribute a warm-frame gap to the
  vk-timing table alone.
- Trap: `vkCreateDevice` intermittently fails with INITIALIZATION_FAILED on the
  GB10 host, and the run then silently falls back to software. Grep every leg's
  log and discard the leg if it did.
- Next bucket: warm vulkan is still about 1 s over cpu_simd (1.6 s).
  `font_composite` (about 430 ms per frame, mostly `font_packed_params`) and
  `image_composite` (about 315 ms per frame, mostly `image_source_alloc`) lead.
- Trap (fixed 2026-11-30): the typed atlas copy is PARKED
  (`font_atlas_deferred_*`) and drained only by `_flush_pending_compute`. Any
  font submit that is not the frame flush (oracle mode, a VulkanBackend
  without `enable_frame_batching`) must call `font_atlas_drain_deferred_upload`
  first, or its glyphs sample an atlas that was never written.
- Trap (fixed 2026-11-30): every composite that writes the framebuffer
  outside `_dispatch_framebuffer_checked` must record its own damage
  (`hint_damage` + `consume_damage_hint`). The native readback refreshes only
  the damage union when the host mirror is valid, so a composite that records
  nothing loses its pixels. The font composite folds its quads' bounding box;
  the image composite already folds its destination rect.
- LCD gate at the surface edge: the packed font kernel tests opacity on
  ON-surface pixels only, matching the CPU lane's quad clip (#13038). The
  host-side LCD veto for clip-trimmed edge quads (`vulkan_font_lcd_veto_keys`)
  encoded the old CPU rule and was removed with it; Draw IR clips all text, so
  on a real page the veto, not the shader, was the bigger half (139 px on
  html.html). Vulkan html.html 900x760 is now byte-identical to cpu_simd.
  Regenerate `backend_vulkan_font_spirv.spl` from the .comp with
  `glslangValidator -V` + `scripts/tool/spirv-to-spl-words.shs`, then run
  `check-font-atlas-batch-spirv-pinned.shs`.
- Pixel oracles: `engine2d_vulkan_text_upload_damage_parity_spec`,
  `engine2d_vulkan_lcd_text_surface_edge_parity_spec` (test/02_integration/gpu)
  compare vulkan against cpu_simd for the whole surface at odd widths.

## Hosted GUI content follows the compositor backend (2026-11-30)

- `HostCompositor._taskbar_render_input` renders GUI-session windows with
  `gui_session_content_frame_selected(.., executor.selected_backend())`, which is
  `SIMPLE_GUI_BACKEND` (unset ⇒ `software`). `""`/`auto`/CPU names stay on CPU.
  Pixel-free per-window receipts are in `HostCompositor.gui_content_receipts`. A GPU
  failure re-renders on CPU with `gpu_fallback_reason` set and logs
  `[hosted-wm] gui-content-gpu-fallback` once per reason. Spec:
  `test/03_system/gui/gui_content_consumer_backend_spec.spl`.
- Trap: do not test the fallback with a `metal`-selected executor on Linux. The
  parent Draw IR is rejected (`shared-metal-parent-required`) and retried
  through the direct path with `auto`, which overwrites the receipt. Use an
  unknown backend name instead.
- Trap: the first Vulkan frame of a process can be `cpu_mirror`. The consumer
  path then records one `unproven-readback:cpu_mirror` CPU fallback, so specs
  warm up first.
- The SimpleOS `Compositor` and `DesktopShell` GUI paths are still CPU-only.
  GPU backends are refused in-guest (`engine2d_baremetal_hardware_refusal`).

## Warm-frame hot path on html.html (2026-12-01)

- Measured in the seed interpreter (`SIMPLE_EXECUTION_MODE=interpreter`,
  `SIMPLE_WEB_HIDE_SCROLLBARS=1`, `SIMPLE_TIMEOUT_SECONDS=0`) with
  `examples/06_io/ui/web_render_page_bench.spl` at 900x760. A warm frame is
  paint only (the layout/Draw IR cache hits).
  - Vulkan warm frame: ~1.91 s -> ~1.28 s.
  - cpu_simd: unchanged at ~1.2-1.27 s.
  - The frames are byte-identical (`cmp`) at 900x760 and at 3840x2160.
- **Fix 1.** `vulkan_font_pixels_checksum` cost ~675 ms of the Vulkan frame.
  - It runs on every readback through `vulkan_font_promote_flushed_batch`.
  - It was an indexed i64 FNV walk; it is now a `for px in pixels` u64 loop.
  - The output bits are the same, pinned in `backend_vulkan_font_spec`.
- **Fix 2.** `_draw_shadow_rect_device` built both coverage profiles over the
  whole padded shadow region.
  - Two catalog sections are ~10,000 px tall, so that was 10,058 rows (~287 ms).
  - It now crops to the surface first, as `emu_draw_shadow_rect_outside` does.
  - It uses the global-coordinate `engine2d_blur_step_profile`, which is
    translation invariant.
  - Spec: `backend_vulkan_shadow_frame_crop_spec`. A wrong profile origin
    fails 3 of its 5 examples.
- Trap: in the default hybrid mode the same page renders in 50-120 ms. Run in
  interpreter mode, or these costs are invisible.
- Trap: the interim seed `f43f68c218e` has no `vulkan` cargo feature, so a
  Vulkan run quietly falls back. Use a `--features vulkan` seed and set
  `SIMPLE_2D_BACKEND_STRICT=1`.
- Style-property linear scans (~100 ms) are left alone: a typed-binding
  variant is ~2x faster, but the binding is deliberate native hardening
  (4d3f37e3e9e).

## Warm-frame memos: unmanaged faces + large gradients (2026-12-01, second pass)

- Same harness as above. Warm frame, 3 runs x 3 frames, alternating order:
  - Vulkan 900x760: ~0.96-1.03 s -> ~0.70-0.88 s (median ~0.74).
  - cpu_simd 900x760: ~1.20-1.49 s -> ~0.94-1.02 s.
  - 4K (n=1): Vulkan ~2.6 s -> ~2.2-2.3 s; cpu_simd ~3.89 s -> ~3.59 s.
  - Frames are byte-identical (`cmp`, last of 4 frames, i.e. the memo HIT
    path) at 900x760 and 3840x2160, Vulkan and cpu_simd, and in hybrid mode.
    Peak RSS is unchanged.
- **Fix 1: unmanaged face memo** (`_unmanaged_face_load`, `font_renderer.spl`).
  - `select_font_identity` on html.html switches face 17 times per warm
    frame between platform faces (Liberation Sans Regular/Bold/Italic,
    DejaVu Sans Mono). These are UNMANAGED identities, so every switch ran
    `FontRasterizer.load_unmanaged`: read the whole file, cut the face out,
    re-validate the tables. That was 59 of the 78 ms in `select_font`.
  - Only the validated BYTES are memoized, per `path#face`, keyed on the file
    size. `_try_install_ttf` still drops the glyph cache and re-keys the atlas,
    so LCD, size and render-config keys are untouched.
    `unmanaged_admissible` runs on every load, hit or miss.
  - Trap: an mtime stamp would catch a same-size rewrite, but
    `rt_file_modified_time` has no export in `runtime_native.c`, which also
    links this module; `rt_file_size` does. The same-size gap is documented.
  - Spec: `unmanaged_face_memo_spec` (A,B,A reads twice; rewrite re-reads;
    deleted file fails).
- **Fix 2: large linear-gradient memo** (`emu_draw_linear_gradient_stops`).
  - The 810x97 120deg header was ~170 ms of every warm frame: 54 ms LUT and run
    thresholds, 116 ms row runs. Forcing the per-pixel path instead cost
    +90 ms, so this is not a path-selection problem.
  - Boxes of the runs size class (>= 65536 px) store their finished row
    blocks, keyed by size, visible row window, angle and stops (not x/y).
    A repaint replays the blits. Entries are immutable and the list is swapped
    in one assignment. Bounds: 4 entries, 4M px.
  - This is a warm-frame cache. The cold frame, and a scroll that moves the
    visible window, are unchanged.
  - Spec: `emu_linear_gradient_stops_runs_spec`, last example.
- Warm frames do ZERO glyph rasterizations (counted at
  `GlyphCache.record_rasterization`). The remaining text cost (~310 ms
  Vulkan) is staging and compositing, not re-rasterization after face
  switches.
- Remaining warm Vulkan cost (~0.74 s), ranked:
  1. Text ~332 ms: `select_font` 22.
  2. Styled rects ~316 ms: borders 92, background 87, shadow 48. The
     background remainder is bulk fills, e.g. ~12 ms for one 900x760 visible
     fill.

## Gray glyph A8 preblend on the GPU kernels (2026-12-04)

- #14174 put Skia's A8 preblend (`engine2d_gray_preblend`, 8 luminance-bucket
  tables, gamma 76/64, contrast 51/255) on the CPU gray composites only. The
  GPU kernels drew bare coverage: 64 px gray text on Vulkan differed from
  cpu_simd by 134-171 px per line (`engine2d_vulkan_gray_preblend_parity_spec`).
- **Vulkan** (`shaders/font_atlas_batch.comp`): header word 7 **bit 30** marks
  the 8 x 256 tables (`engine2d_gray_preblend_bucket_tables`). They sit after
  the glyph records and the LCD per-glyph words, and before the LCD colour
  tables. The shader picks the bucket from the colour with the CPU's integer
  maths: canonical 3-bit channels, then `(54r+183g+19b)>>8>>5`. With bit 30
  clear the layout is byte-identical to before. The table bytes are serialised
  once per process and appended to each batch's params (8 KB).
  `composite_font_batch(..., gray_preblend)` carries `Engine2D.set_gray_preblend`.
  The oracle mode uses `font_atlas_subrect_pixels_preblended` (common).
  SPIR-V is re-pinned (`check-font-atlas-batch-spirv-pinned.shs`).
- **CUDA**: the ordered kernel `simple_font_lcd_batch_v1_u32` takes a 14th
  arg, the device gray tables (uploaded once per context; null means bare
  coverage). Non-LCD gray text on CUDA now goes through this kernel with its
  LCD branch off. Before this change the per-quad v1 kernel declined, and
  every such draw fell back to the host (target `cpu`).
  - PTX regen: `nvcc 13.0.88 --ptx -arch=compute_75 -ccbin /usr/bin/clang-18`.
    nvcc 13 refuses clang >= 21; never use gcc. This recipe reproduced the old
    pin byte for byte before the edit.
- **Metal**: the packed MSL uses the same word 7 bit 30 and table layout.
  `metal_font_packed_parity_spec` proves the packing equals Vulkan's. The
  per-quad Metal kernel has no tables, so preblended text goes to the host.
  This path has NOT been run on a Metal device; the MSL is only syntax-checked
  under a C++ shim.
- Still bare coverage: the runtime-glsl Vulkan kernel; the legacy per-quad
  Vulkan kernel; the CUDA v1 per-quad kernel, still used by
  `draw_font_batch_with_readback` and by the preblend-off fallback after an
  ordered-kernel decline; OpenCL; and ROCm. Not run: the `cuda_vulkan` lane.
  Not measured: the cost of the extra 8 KB of params per Vulkan batch.
- Catalog evidence (seed `f43f68c218e`, nvidia ICD): the 8 pages through
  `check-chrome-catalog-pixel-diff.shs --simple-only`, at 1x (900x760) and 4x,
  are `cmp`-identical between vulkan and cpu_simd.

## Web catalog + canvas probes: Vulkan == cpu_simd (2026-12-05)

- Measured at release/1.0.0 `9279068b525`, interim seed `4782e31b6ea`
  (vulkan,cuda; interpreter), NVIDIA GB10, `SIMPLE_2D_BACKEND_STRICT=1`. The
  Vulkan frame is byte-identical (`cmp`) to cpu_simd on all 56 legs:
  - 8 catalog pages at 900x760 at 1x and 4x, 901x757 at 3x, 333x517 at 1x and
    3840x2160 at 1x;
  - 8 `canvas_chrome` probe pages at 400x300 at 1x and 4x.
- Against Chrome 159 CPU raster (`pixel_diff --pair`, tol 8) all 8 catalog
  pages are 0 px at 1x and at 4x on both lanes. There is no Vulkan-only gap on
  these pages; a difference from Chrome is a shared (layout / paint) one.
- `check-engine2d-backend-parity.shs`: PASS, 38 primitives, 0 bytes differing.
- RenderDoc capture of `overview.html` at 900x760 on lavapipe passes
  (`rdoc_capture_simple_vulkan`, RenderDoc home
  `/home/yoon/toolchains/renderdoc/build`, which now carries
  `etc/vulkan/implicit_layer.d`; no shim needed): `num_captures=1`, 2.2 MB
  `.rdc`, 79 `vkCmdDispatch`.
- Pin: `canvas_probes_vulkan_cpu_parity_spec` covers the six probes that had
  no Vulkan row (stroke, path fill, dash, clip + gradient, text, text2) at 4x,
  up to 4800 device px wide. The canvas bitmap is rastered by the script
  runtime and reaches the frame as an image, so on Vulkan these pages test the
  image composite, not canvas path code.
- Trap: rendering a `canvas_*_probe.html` page whole and diffing it against a
  Chrome screenshot shows 2-9 % off on BOTH lanes. Those probes write their
  `getImageData` dump into a `<pre>` from script, which the page render does
  not apply. Their specs compare the canvas cells only; use those numbers.
- Trap: `cmp -l a b | wc -l` prints 0 when a file is missing. Check the files
  exist (or compare `sha256sum`) before calling two frames identical.
- Stale specs fixed (spec-side only, no renderer change):
  - `vulkan_named_retry_spec` asked the auto lane for a "web" page, which
    stays on software since todo 860, so the one-attempt rule on the Vulkan
    candidate was not exercised. It now asks for the 2D workload.
  - `engine_vulkan_font_route_spec` pinned 28 `Engine2D(` sites; the engine
    has 30, every one seeding `font_owner`.
  - `vulkan_compute_oracle_spec`, showcase example, passed a font FILE PATH to
    `resolve_font_metrics`, whose first argument is a family. An unknown
    family now resolves to the host default face (Liberation Serif), so the
    metrics identity no longer matched the loaded Noto Sans Mono face. It now
    passes the registry family name `"Noto Sans Mono"`.
- Still red on this host in a sweep of the 91 `*vulkan*_spec.spl` files under
  engine2d paths, not triaged here (several report an empty source read, so
  they may be a moved file and not drift): eight
  `test/01_unit/check/vulkan_engine2d_*_contract_spec` files,
  `vulkan_sffi_provider_ownership_spec`, `vulkan_sffi_provider_parity_spec`,
  `engine2d_vulkan_2d_perf_contract_spec`. All are source-text contract specs;
  none renders a frame.
  The presenter contract specs read files that do not exist on release/1.0.0
  (`gpu/engine2d/vulkan_presenter.spl` in both tiers,
  `runtime/src/vulkan_graphics_runtime_presenter.rs`,
  `interpreter_extern/vulkan_presenter.rs`).

## Web pages on the Vulkan lane (2026-12-29)

- A CSS opacity group is a pooled offscreen layer. It draws with the font
  renderer of its parent, and its backend is parked on the parent between layers
  (`embed_scratch_layer`), so the glyph atlas is uploaded once and not once per
  group. A new kind of layer must do the same.
- An unchanged frame is downloaded from the device again and compared with the
  checksum of the frame that painted it (`simple_web_layout_engine2d_fast.spl`).
- `cpu_simd` and `software` are equally fast on the seed: three blend-span
  externs have no native symbol there and go through the interpreter.
- Compare two trees by turns and on a quiet machine: a repaint of one tree
  varied between 47 and 77 ms while other builds ran.

## Software lane and theme pictures (2026-12-30)

- Every constructor stores `software_backend: Some(sw)`, one object with
  `backend`. A bare `sw` becomes a second rasterizer in the interpreter, and the
  drawings of one of the two are lost. Test: `offscreen_engine_spec.spl`.
- Glass over one opaque colour skips the blur and paints one pixel per row
  (`engine2d_slots_flat`). Compiled code takes this path, the interpreter does not.
- Take a picture out of a pool with `engine2d_draw_ir_image_shared`. A picture
  that a method returns, or that is bound to a name, is copied by compiled code:
  8 MB a frame for the glass of a 1280x800 screen.

## CPU lane cost per pixel (2026-12-31)

- Native `[u32]` surfaces take **8 bytes a pixel**. Opaque fills and copies are
  row `memmove`s already, so they are bound by memory and stay several times
  slower than Cairo until the runtime has packed `[u32]` arrays.
- `_sw_blend_const_rect_rows` gathers `SW_BLEND_CHUNK_PIXELS` at a time into one
  reused scratch. A scratch the size of the rectangle cost 1.6 times as much.
  The kernel can also blend in the surface itself, faster still in native code,
  but the seed's JIT repacks the whole array at every extern call.
- Benchmark: `test/05_perf/graphics_2d/bench_2d_1080p_ops.spl`. Its image hashes
  must not depend on the lane or the build. Use many alternating pairs: single
  pairs vary by a factor of two on a shared machine.
- Manual: `doc/06_spec/03_system/engine/render_2d_backend_choice_spec.md`
