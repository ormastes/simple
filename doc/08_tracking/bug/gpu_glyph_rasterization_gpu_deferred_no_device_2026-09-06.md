# GPU glyph rasterization is NOT-STARTED on Vulkan and Metal; deferred for want of a device

Date: 2026-09-06
Status: BLOCKED (2026-12-18; blk_vulkan_native_renderdoc_host; prior: OPEN — Metal half: all 4 closing criteria met 2026-12-12. Vulkan half: 3 of 4 met 2026-12-12 on MoltenVK (Vulkan-on-Metal, not a native Vulkan driver): outline->coverage kernel, device_readback, CPU pixel diff; RenderDoc `.rdc` NOT met (needs a Linux/Windows Vulkan host). See 2026-12-12 addenda.)
Area: lib / gc_async_mut / gpu / engine2d — font offload

All `file:line` below were read at `origin/main` `461e48379ff` (2026-09-06).
Re-anchor by symbol before trusting a line number on a later tip.

## Symptom

Neither the Vulkan nor the Metal 2D backend rasterizes glyphs on the GPU. Both
rasterize on the CPU and then move already-lit pixels to the device:

| backend | what actually happens | file:line |
|---|---|---|
| Vulkan, bitmap default font | `text_blit_buffer` CPU raster, then `draw_image_blend` | `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl` `me draw_text` / `me draw_text_bg` |
| Metal, hi-res text | host `_hires_glyph_coverage` raster, then blit | `src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl` `me draw_text_hires` |
| both, atlas lane | atlas **lookup + composite**, not rasterization | `src/lib/common/gpu/font_atlas_composite.spl` `font_atlas_subrect_pixels` |

**The atlas blit is a lookup, not a raster.** `kernel_glyph_atlas_blit`
(`backend_metal.spl:708`, `:1914`) samples an atlas the host already filled and
composites coverage; it computes no outline, no coverage, no scan conversion.
Conflating the two is the recurring reading error this record exists to stop —
"Metal blits glyphs on the GPU" is true and is *not* "Metal rasterizes glyphs on
the GPU".

## What already exists, so the gap is narrower than "no GPU glyph work"

- **Bitmap glyph raster on the generated-kernel lane is real and present** for
  three providers: `cuda_session.spl:394`, `opencl_session.spl:417`,
  `rocm_session.spl:242`, each `me bitmap_glyph_raster_kernel(width, height,
  args_ptr)`. That is a genuine GPU rasterizer for the 5x7 bitmap font.
- **Metal blits bitmap glyphs on-GPU** through the atlas kernel above.
- **Vulkan's font-atlas composite lane is real** (`backend_vulkan_font.spl`,
  fenced dispatch), and `Engine2D.draw_text` already routes TTF/vector text into
  it (`engine.spl` `me draw_text` -> `draw_text_configured` ->
  `_draw_font_batch_staged` -> `_draw_font_batch_plan`). PR #422 (OPEN as of
  2026-09-06) adds the bitmap 5x7 path to that same lane.

The missing piece is therefore specifically: **a GPU *vector* (outline ->
coverage) rasterizer for Vulkan and Metal.** Nothing else.

## Why it is deferred rather than built

1. **No GPU device on this host.** A rasterizer is a pixel-correctness claim;
   every device-free proof available here (word-layout parity, frame-contract
   predicates, CPU twins) pins the *plumbing*, never a rasterized pixel. Building
   one and shipping it green from device-free specs would manufacture exactly the
   class of false evidence PR #410 was opened to remove.
2. **No Metal device evidence exists on this machine at all** — see the DirectX
   record's sibling note and the wiki entry; `build/test-macos-metal-render-log-pass/capture.env`
   is a hand-written fixture (literal `macos_metal_gpu_capture_artifact_magic=XCODE-GPUTRACE`,
   with `-fail`, `-bad-capture-magic`, `-missing-inputs` sibling fixture dirs),
   and `doc/08_tracking/test/test_result.md` records both Metal perf specs as
   `unknown`, never a pass.
3. The narrower verifiable step (bitmap text -> existing Vulkan atlas lane) was
   taken instead, in PR #422.

The existing `# TODO: [gpu]` markers for this gap **stay TODOs**. Deferred is not
done; do not convert them to NOTE (`.claude/rules/code-style.md`).

## Closing evidence (what flips Status)

A real GPU device that rasterizes glyphs, with a captured trace:

- a Vulkan or Metal host that executes an outline -> coverage kernel, and
- a captured frame trace from that device (RenderDoc `.rdc` / Xcode `.gputrace`
  produced by the tool, **not** a hand-written `capture.env`), and
- readback whose provenance is `device_readback` — not `cpu_fallback`,
  `host_cache_after_device_copy`, `completion_unknown` or `readback_failed`
  (`backend_vulkan.spl:1468-1519` emits all five literals), and
- a pixel diff against the CPU rasterizer for the same face/size, recorded.

Anything short of all four leaves this record OPEN.

---

## 2026-11-11 addendum — lane ne11 (P3 traverse, batch ne11)

**Verdict: DEFERRED re-confirmed — keep OPEN (hardware-gated, BLOCKED on this lane).**

- The gap is unchanged by design: no GPU *vector* (outline -> coverage) glyph
  rasterizer exists for Vulkan or Metal on the current tip; CPU raster + device
  blit remains the architecture (`engine2d/backend_vulkan.spl` `draw_text`,
  `backend_metal.spl` `draw_text_hires`, `font_atlas_composite.spl`).
- This Windows P3 lane has no Vulkan/Metal device evidence path; the four-part
  closing evidence (executed outline->coverage kernel, tool-produced
  `.rdc`/`.gputrace`, `device_readback` provenance, recorded pixel diff vs CPU)
  cannot be manufactured here, and this record explicitly forbids device-free
  closure.
- Grant: a lane with a real GPU — Linux Vulkan host under RenderDoc
  (`sh scripts/check/check-gui-vulkan-window.shs`-class capture + a new
  outline->coverage kernel spec), or a macOS Metal host producing an Xcode
  `.gputrace` — owns closure. Until then the `# TODO: [gpu]` markers correctly
  stay TODO per `.claude/rules/code-style.md`.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: DEFERRED re-confirmed — unchanged from the 2026-11-11 ne11 addendum.
No GPU *vector* (outline -> coverage) glyph rasterizer for Vulkan or Metal
exists at this tip; CPU raster + device blit remains the architecture, and the
four-part closing evidence (executed outline->coverage kernel, tool-produced
`.rdc`/`.gputrace`, `device_readback` provenance, recorded pixel diff vs CPU)
cannot be manufactured on this device-free Windows lane. The `# TODO: [gpu]`
markers correctly remain TODOs. Grant unchanged: a real-GPU lane (Linux
Vulkan under RenderDoc, or macOS Metal producing an Xcode `.gputrace`) owns
closure.

## 2026-12-09 Apple M4 Status Note

- CPU `sfnt_glyf` glyph outline rasterization + GPU atlas upload/blit remains the active implementation (`test/02_integration/rendering/sfnt_glyf_bungee_native_probe.spl` passes natively on Apple M4 with `sfnt_glyf_bungee_native_status=pass width=62 height=72 pixels=4464`).
- No GPU outline-to-coverage compute/fragment glyph rasterizer or Xcode `.gputrace` capture exists on this branch; **recommended DB status: remain `open`**.

---

## 2026-12-12 addendum — Metal outline -> coverage kernel (device-verified; record stays OPEN)

Implemented `kernel_glyph_outline_coverage` in
`src/lib/gc_async_mut/gpu/engine2d/metal_glyph_outline_raster.spl`
(`metal_rasterize_glyph_outline`). The kernel receives only a closed directed
edge list (`glyph_outline_from_rows` emits one unit square per lit cell of an
8x16 glyph; no bitmap/atlas is bound), runs a nonzero winding-number test per
glyph-space sample, and bilinearly filters to 0..256 coverage with the same
pixel->glyph mapping as the CPU `_hires_glyph_coverage`. No CPU fallback: a
failure returns the failing stage (`no_metal_device`, `pipeline_failed`,
`dispatch_failed`, `readback_failed`, `buffer_failed`).

Device run (Apple M4, macOS 26.5, `libspl_metal.dylib` sha256 prefix
`11b01bff134675e3`; native probe built by the deployed
`bin/release/aarch64-apple-darwin-macho/simple native-build
test/03_system/gpu/metal_glyph_outline_raster_native_probe.spl`, run with
`SIMPLE_SPL_METAL_PATH=build/sffi/libspl_metal.dylib`):

```
GLYPH_RASTER glyph=A size=16x32 source=device_readback pixels=512 edges=156 lit=248 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=A size=24x48 source=device_readback pixels=1152 edges=156 lit=490 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=A size=37x61 source=device_readback pixels=2257 edges=156 lit=1103 max_diff=1 mismatches_gt1=0
GLYPH_RASTER glyph=g size=16x32 source=device_readback pixels=512 edges=160 lit=264 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=g size=24x48 source=device_readback pixels=1152 edges=160 lit=518 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=g size=37x61 source=device_readback pixels=2257 edges=160 lit=1179 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=at size=16x32 source=device_readback pixels=512 edges=172 lit=272 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=at size=24x48 source=device_readback pixels=1152 edges=172 lit=536 max_diff=0 mismatches_gt1=0
GLYPH_RASTER glyph=at size=37x61 source=device_readback pixels=2257 edges=172 lit=1203 max_diff=0 mismatches_gt1=0
GLYPH_RASTER_VERDICT worst_max_diff=1 tolerance=1 PASS
```

Tolerance: |gpu - cpu| <= 1/256 per pixel (float32 GPU vs f64 CPU truncation).

Closing criteria, Metal half:
1. outline -> coverage kernel executed on a Metal device — **MET** (above).
2. tool-produced `.gputrace` — **NOT MET**. `libspl_metal.dylib` exports no
   `MTLCaptureManager` entry (`nm -gU` shows none; `spl_metal.m` has no capture
   code), so the tool cannot produce one. Remaining work: add an
   `rt_metal_capture_begin(path)/end` SFFI pair to `src/runtime/spl_metal/spl_metal.m`
   (MTLCaptureDestinationGPUTraceDocument, needs `MTL_CAPTURE_ENABLED=1`) and
   wrap the probe dispatch in it.
3. `device_readback` provenance — **MET**.
4. pixel diff vs CPU raster recorded — **MET** (above).

Vulkan half: not started. Record stays OPEN.

Toolchain facts found on the way (deployed binary, 2026-12-12):
- `bin/simple test`/`run` are interpreter lanes; `metal_sffi._metal_ensure_loaded`
  returns false under `_metal_is_interpreter_mode()` by design, so the SSpec
  (`test/03_system/gpu/metal_glyph_outline_raster_spec.spl`) asserts the
  outline contract and the honest `no_metal_device` verdict there; device
  evidence comes from the native probe.
- `rt_gui_get_glyph_8x16` is an unbound extern in the deployed interpreter
  (`unbound extern function: rt_gui_get_glyph_8x16 (no runtime binding)`); the
  probe/spec use literal 8x16 rows.
- f64 `.to_i32()` is unresolved in the deployed interpreter (`unresolved method
  call: to_i32 (receiver kind f64)` at `backend_metal.spl` `_hires_glyph_coverage`);
  the CPU oracle now uses `as i32` (same truncation semantics).
- native-build of a probe at the checkout root fails `SCV-E-ADMISSION:
  source-inventory-scope-unsupported`; and the native binary does not find
  `build/sffi/libspl_metal.dylib` from a worktree whose `build` is a symlink
  without `SIMPLE_SPL_METAL_PATH`.

### 2026-12-12 (later) — criterion 2 met: tool-produced `.gputrace`

The earlier "NOT MET" note above was wrong about the library: PR #16280 had
already added `spl_metal_capture_begin_raw(device, path_ptr, path_len)` /
`spl_metal_capture_end()` to `src/runtime/spl_metal/spl_metal.m`, and the
deployed `build/sffi/libspl_metal.dylib` (sha256 prefix `11b01bff134675e3`)
exports both. `metal_rasterize_glyph_outline(..., capture_path)` now wraps the
glyph dispatch in begin/end (dlsym from the same library), and the native probe
captures when `GLYPH_RASTER_GPUTRACE=<path>` is set. Run (Apple M4):

```
MTL_CAPTURE_ENABLED=1 GLYPH_RASTER_GPUTRACE=$PWD/tmp/glyph.gputrace \
  SIMPLE_SPL_METAL_PATH=build/sffi/libspl_metal.dylib ./tmp/glyph_probe
GLYPH_RASTER_CAPTURE path=.../tmp/glyph.gputrace source=device_readback capture=captured
GLYPH_RASTER_VERDICT worst_max_diff=1 tolerance=1 PASS
$ plutil -p tmp/glyph.gputrace/metadata
  "DYCaptureEngine.captured_frames_count" => 1
```

The bundle (1.4 MB) contains `kernel_glyph_outline_coverage` in
`device-resources-*`. The 9 diff rows were re-run in the same session and are
identical to the table above. (The first native-build retry hit a transient
`Failed to write LLVM IR to $TMPDIR` AOT error; a rerun built cleanly.)

Metal half: criteria 1-4 all **MET**. Record stays OPEN for the Vulkan half
(no Vulkan outline->coverage kernel, RenderDoc `.rdc`, or Vulkan readback diff yet).

### 2026-12-12 (Vulkan) — outline -> coverage kernel on MoltenVK; `.rdc` still open

Vulkan twin of the Metal kernel:
`src/lib/gc_async_mut/gpu/engine2d/shaders/glyph_outline_coverage.comp`
(GLSL compute, line-for-line port of `kernel_glyph_outline_coverage`), pinned
SPIR-V in `backend_vulkan_glyph_outline_spirv.spl` (`glslangValidator -V
--target-env vulkan1.1` (glslang 16.3.0) + `scripts/tool/spirv-to-spl-words.shs`, sha256
`2c4838755088d03f7c021aa6b2b5a0e8182918019fac1a090335617fbeed0a36`, 7128 bytes,
`spirv-val` clean), host side `vulkan_rasterize_glyph_outline` in
`vulkan_glyph_outline_raster.spl`. Same input as Metal
(`glyph_outline_from_rows` edge list only: binding 0 = `ivec4` edges, binding 1
= `int` coverage, 20-byte push constants; no bitmap/atlas bound). The coverage
buffer is pre-filled with -1, so a pixel the kernel did not write cannot read
as coverage (`unwritten=0` below). No CPU fallback: a failure names its stage
(`no_vulkan_device`, `select_device_failed`, `pipeline_failed`,
`buffer_failed`, `dispatch_failed`, `readback_failed`).

Device run — Apple M4, macOS 26.5, **MoltenVK 1.4.1 (Vulkan-on-Metal), not a
native Vulkan driver**, `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`.
Runner: vulkan-featured Rust seed `build/cargo-browser-bugs/release/simple`
(sha256 `ef063a4cbe14250d43488eb7121efdec6c5d00a96c473f27585e7ab8547d4835`),
`simple test test/03_system/gpu/vulkan_glyph_outline_raster_spec.spl` (2/2).
The Simple code (host packing and the CPU oracle `_hires_glyph_coverage`) is
interpreted by the seed; the SPIR-V kernel, dispatch and readback are native
Vulkan calls (same lane as PRs #16338/#16366):

```
VK_GLYPH_RASTER glyph=A size=16x32 source=device_readback device=Apple M4 pixels=512 edges=156 lit=248 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=A size=24x48 source=device_readback device=Apple M4 pixels=1152 edges=156 lit=490 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=A size=37x61 source=device_readback device=Apple M4 pixels=2257 edges=156 lit=1103 unwritten=0 max_diff=1 mismatches_gt1=0
VK_GLYPH_RASTER glyph=g size=16x32 source=device_readback device=Apple M4 pixels=512 edges=160 lit=264 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=g size=24x48 source=device_readback device=Apple M4 pixels=1152 edges=160 lit=518 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=g size=37x61 source=device_readback device=Apple M4 pixels=2257 edges=160 lit=1179 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=at size=16x32 source=device_readback device=Apple M4 pixels=512 edges=172 lit=272 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=at size=24x48 source=device_readback device=Apple M4 pixels=1152 edges=172 lit=536 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER glyph=at size=37x61 source=device_readback device=Apple M4 pixels=2257 edges=172 lit=1203 unwritten=0 max_diff=0 mismatches_gt1=0
VK_GLYPH_RASTER_VERDICT device=Apple M4 worst_max_diff=1 tolerance=1 failed_cases=0 PASS
```

`lit` and `max_diff` are identical, case for case, to the Metal table above.
Control: the same spec with `VK_ICD_FILENAMES` pointing at a missing file
prints `VK_GLYPH_RASTER_VERDICT no_vulkan_device (diff not run)` and asserts
that verdict instead of a diff.

Closing criteria, Vulkan half:
1. outline -> coverage kernel executed on a Vulkan device — **MET on MoltenVK
   only** (Vulkan API over Metal; no native Vulkan driver has run it).
2. tool-produced RenderDoc `.rdc` — **NOT MET**. No `renderdoccmd` is installed here and upstream ships no macOS
   build (`scripts/setup/setup-gui-web-2d-vulkan-env.shs`), so none was produced. Needs a Linux or Windows
   Vulkan host running this spec under RenderDoc.
3. `device_readback` provenance — **MET** (MoltenVK).
4. pixel diff vs CPU raster recorded — **MET** (above, worst 1/256).

Also not covered: a compiled native binary (the run is seed-interpreted), and
no `check-*-spirv-pinned.shs` guard pins the new blob to its `.comp` (same as
the affine-coverage and rounded-rect blobs; regenerate with the two commands in
the blob header). Record stays OPEN for criterion 2 and a native-Vulkan-driver run.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_vulkan_native_renderdoc_host`; `environment`).
