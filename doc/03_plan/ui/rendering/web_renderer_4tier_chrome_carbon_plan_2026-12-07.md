# Carbon Plan & Review: 4-Tier Web Renderer vs Chromium (`PERF-Q5C-WEB-RENDER-CHROME`)

**Date:** 2026-12-07  
**Base Commit:** `origin/release/1.0.0` (`e448b2cd341`)  
**Carbon Pack:** `simple_gc_async_mut` (`1.0.0`, `RELINK_ONLY` — zero public API signature changes)  
**Target Hardware:** Linux `aarch64` (20-core ARM Cortex-X925/A725, NVIDIA GB10 `compute_cap=12.1`, 48 SMs, CUDA 13.0, Vulkan 1.4.312 NVIDIA driver `580.173.02`)  
**Peer Baseline:** Google Chrome for Testing `159.0.8154.6` (`chromium-1255/chrome-linux-arm64/chrome` and `chromium_headless_shell-1255/chrome-headless-shell-linux-arm64/chrome-headless-shell`)

---

## 1. Already-Done Optimization Audit (Zero Duplication Ledger)

Audit of existing `release/1.0.0` web rendering optimizations preserved verbatim without line or semantic duplication:

| Module / Harness | Already-Landed Optimization | Preserved Contract |
|---|---|---|
| `simple_web_html_layout_renderer_paint_tiles.spl` | Fixed 256px `TileGrid` (`TILE_PX = 256`, `TILE_MARGIN_PX = 512`), 2-pass flat CSR `TileBins`, negative-coord `tile_floor_div`, 64-bit FNV-1a `tile_checksum`, T3 backward-occlusion predicate `tile_occluder_slot`, linear `tile_op_buffer_finish` | Pure functions, zero Dicts, `SIMPLE_WEB_TILE_PAINT` gate |
| `simple_web_html_layout_renderer_paint_tiles_gpu.spl` | Shared T1/T3 tile culling routed into `engine2d_draw_ir_render_tiled`, parent-sampling `_tile_lane_requires_ordered_replay` correctness fallback, retained damage/pyramid/plan entries (`tile_lane_render_retained_{damage,pyramid,plan}_into`), honest `Engine2DReadback` provenance | `SIMPLE_WEB_TILE_GPU` gate, zero fake device claims on CPU fallback |
| `simple_web_layout_engine2d_fast.spl` & `simple_web_html_engine2d_presenter.spl` | No-mirror 1x1 clip fast mode, single-FFI-hop readback, GPU-paint economics & measured crossover gate (`web_gpu_paint_economics`) | `simple_web_layout_render_html_engine2d_result` |
| `src/lib/gc_async_mut/gpu/engine2d/` (`backend_software.spl`, `backend_vulkan.spl`, `backend_cuda.spl`, `draw_ir_adv.spl`) | `64x64` L1-tiled `SoftwareBackend`, `simd_isa_provider` span dispatch, `engine2d_draw_ir_render_tiled` single-submit batching & `prove_occlusion` barriers, Chrome 159 `color.spl` / `engine2d_blend_u32` parity | Bit-exact blend formula in `src/runtime/runtime_simd_dispatch.c` |
| `test/05_perf/web_render_chrome/` & `src/app/browser/vulkan_cpu_chrome_bench.spl` | 4 HTML fixtures (`static_page`, `scroll_heavy`, `layout_stress`, `paint_heavy`), fail-closed `chrome_runner.spl` / `simple_runner.spl`, `trace_normalizer.spl`, `report_spec.spl` | 4K (`3840x2160`) viewport parity & NFR 2B `16.7 ms` 60 Hz budget |

---

## 2. Four-Tier Simple Architecture vs Chromium

All four Simple execution tiers consume the identical `DrawIrCommand` display list and `256px` `TileGrid` / `TileBins` culling model and satisfy bit-exact per-tile FNV-1a pixel-checksum parity (`0` mismatches across all tiles):

| Tier | Execution Path | Raster / Blend Mechanism | Readback & Residency | Primary Bottleneck Addressed |
|---|---|---|---|---|
| **Tier 1: Bare CPU** | Scalar tile rasterizer (`paint_tiles` + scalar span loop) | Scalar per-pixel `engine2d_blend_u32` over live tiles | Host RAM framebuffer (`33.18 MB` at 4K) | Culls offscreen & occluded tiles/ops before rasterization |
| **Tier 2: SIMD Added** | ARM64 NEON vectorized tile raster/blend (`simd_isa_provider` / `engine2d_blend4_neon`) | 4x/16x `vst1q_u32` opaque fills + 4-lane NEON opaque-dst `src-over` | Host RAM framebuffer (`33.18 MB` at 4K) | Eliminates per-pixel scalar loop latency on solid & blended spans |
| **Tier 3: GPU Used (Readback)** | GB10 CUDA/Vulkan per-tile kernel (`cuda_tile_raster_kernel` / `engine2d_draw_ir_render_tiled`) | 1 GPU block per live non-empty tile (`32x8` race-free tile-aligned threads) | Per-frame H2D bin upload + full `33.18 MB` D2H `cudaMemcpy` readback | Parallelizes tile rasterization across 48 GB10 SMs; D2H dominates frame time |
| **Tier 4: GPU Offloaded (Retained)** | Retained `TileLanePlan` + `TileLaneFrame` (`readback_frame=false`, device-resident `d_fb`) | Persistent device bins + GPU-resident tile raster + fence/sync only | **Zero** per-frame D2H readback & **zero** per-frame H2D re-binning | Removes PCIe/unified-memory copy & host re-binning; locks sub-millisecond 4K frames |
| **Peer: Chromium 159** | Multi-process Blink + Skia + Viz (`chrome` / `chrome-headless-shell`) | Full CSS/SVG/text shaping + Skia Ganesh/Graphite compositor | Cold launch (`--headless=new --screenshot`) vs warm CDP (`rAF` / `captureScreenshot`) | Full web-spec coverage at `134–601 MiB` PSS/RSS & `204–302 MiB` binary footprint |

---

## 3. Concrete Carbon DOD Optimizations (`RELINK_ONLY`)

Implemented in `simple_web_html_layout_renderer_paint_tiles.spl` and `simple_web_html_layout_renderer_paint_tiles_gpu.spl` without altering any `pub` / `export` surface:

1. **Zero-copy `tile_op_buffer_finish`:** Return `buffer` directly when `used == buffer.len()`; skip redundant `out[0]` overwrite when trimming.
2. **Bit-shift `tile_cover_range`:** Replace `_tile_floor_div_i64(..., 256)` division/modulo with `(delta >> 8)` on non-negative deltas while preserving negative-coordinate `floor_div` and `i64` overflow guards.
3. **Single-pass coverage & in-place write cursor in `tile_bin_ops`:** Cache `(tx0, ty0, tx1, ty1)` per op in flat pre-sized `[i32]` arrays during Pass 1 (eliminating duplicate Pass 2 `tile_cover_range` calls and `op.hidden` checks), and reuse `counts` as the Pass 2 write cursor (eliminating the `fill: [i32]` allocation and `starts[t] + fill[t]` addition). Add empty-grid / empty-op early returns.
4. **Unrolled `tile_fnv_step` & backward-scan `tile_occluder_slot`:** Unroll the 8-byte FNV-1a loop (eliminating 7 loop checks per 64-bit word); in `tile_occluder_slot`, exit early on empty bins, compute tile bounds once, and scan backwards from `end - 1` so the latest full-tile opaque barrier returns immediately.
5. **Tile-clamped `tile_lane_pixel_checksums`:** Clamp tile bounds `[tx0..tx1) x [ty0..ty1)` to `[0, fb_w) x [0, fb_h)` once per tile and hoist `y * fb_w` out of the inner `x` loop (zero per-pixel branch checks).
6. **Pre-sized `TileOp` buffer, ordered-replay early exit, and opaque-tile pre-culling in `tile_lane_render_into`:** Pre-allocate `ops` to exact command count (`[TileOp; n]` instead of `push` growth); check `_tile_lane_requires_ordered_replay` before allocating `tx/ty/tw/th` tile-rect arrays; compute `tx/ty/tw/th` via row/col loops without `%`/`/`; and pre-cull plain-fill commands behind full-tile opaque barriers (while preserving exact `ops_occluded` and `ops_rendered` parity with `draw_ir_adv`).
7. **Retained `TileLanePlan` & `TileLaneFrame` reuse (`tile_lane_plan`, `tile_lane_plan_matches_commands`, `tile_lane_render_plan_into`):** Cache `grid`, `bins`, `live`, tile rects, and flat SoA command geometry signatures (`cmd_kinds`, `cmd_xs/ys/ws/hs`, `cmd_clip_*`) so paint-only updates reuse the retained tile plan and `Engine2D` session while rejecting stale geometry with `"stale-tile-lane-plan"`.

---

## 4. Four-Axis Qualification Targets & Parity Gate

| Axis | Acceptance Gate | Measurement Scope |
|---|---|---|
| **Performance** | Simple Tier 2/3/4 p95 & p99 frame time `< 16.67 ms` (60 Hz) at `3840x2160`; `0` missed 60 Hz deadlines across `30` warm frames (`3` warmup); track cold first-frame separately | Four fixtures: `static_page`, `scroll_heavy`, `layout_stress`, `paint_heavy` |
| **Memory** | Report isolated process `VmHWM` (KiB), Chromium multi-process tree `PSS`/`RSS` (`smaps_rollup`), and GB10 CUDA VRAM (`d_fb` + device bins) separately | Zero unbounded post-warmup host/VRAM growth |
| **Storage** | Report stripped native binary bytes, `src/lib/gc_async_mut/gpu/engine2d/shaders/` byte footprint (`45,088 B`), and Chromium `chrome` (`302,321,032 B`) / `chromium-1255` (`421,460 KiB`) | Binary + shader/cache bytes tracked without silent omissions |
| **Startup** | Separate cold first-frame (including plan/upload/GPU init or Chromium process launch) from warm steady-state frame latency | Never mix Chromium cold CLI launch with Simple warm in-process frames |
| **Parity Gate** | **Blocking:** `0` per-tile FNV-1a pixel-checksum mismatches across Bare CPU, SIMD Added, GPU Used, and GPU Offloaded on all 4 fixtures (`135`–`210` tiles); retain explicit CSS/layout parity caveats vs Chromium | Software oracle vs GPU/SIMD readback |
