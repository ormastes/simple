# Simple Browser Vulkan vs CPU vs Google Chrome Benchmark & Quality Report (2026-11-30)

## Scope & Execution Environment

- **Binary:** Native Stage-4 LLVM AOT (`vulkan_cpu_chrome_bench_native`) built from `src/app/browser/vulkan_cpu_chrome_bench.spl` and linked against `build/sffi/libsimple_gpu_vulkan.dylib` (real Vulkan symbols, zero stub fallbacks), `build/sffi/libspl_metal.dylib`, and `build/sffi/libspl_winit.dylib`.
- **Host & Vulkan ICD:** `macos` / `aarch64` (Apple Silicon) running MoltenVK (`VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`).
- **Parameters:** `1280x720` viewport, `warmup_iters = 1`, `warm_iters = 5`, `chrome_iters = 3`.
- **Canonical Receipt:** `doc/08_tracking/perf/simple_browser_vulkan_cpu_chrome_compare.sdn` (`status: "PASS"`, `source: "measured"`).
- **Comparison Grid PNG:** `/Users/ormastes/.gemini/antigravity-cli/brain/e393f47f-b4fc-469c-9ddf-40a95660ebc6/simple_browser_vulkan_cpu_chrome_compare.png` (`sha256: 9ce6b57f76178c7bbed354f242ab972680253b3b2378bcc7949f17cf7ce6fb33`).
- **Whole-Run Resource Usage (`/usr/bin/time -l`):** `85.27s real` (`82.99s user`, `8.26s sys`), maximum resident set size `4,935,565,312` bytes (`4.60 GiB`), peak memory footprint `14,065,971,176` bytes.

## Benchmark & Quality Results

All 4 fixtures executed on real MoltenVK (`vulkan_backend: vulkan`, `vulkan_readback_source: device_readback`, `vulkan_device_identity: 1`) and achieved **100.00% pixel-exact parity** (`vulkan_vs_cpu_e2d_exact_pct = 100.00`) between GPU device rendering + readback and `cpu_e2d` (`Engine2d`).

### Latency (`warm_p50_ms` / `cold_ms` / `warm_p95_ms`)

| Fixture | `cpu_sw` (p50 / cold / p95) | `cpu_e2d` (p50 / cold / p95) | `vulkan` (p50 / cold / p95) | `chrome` (p50 / cold / p95) | `vk / chrome` | `e2d / vk` | `sw / vk` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `static_page` | 97.98 / 1762.38 / 107.78 ms | 260.61 / 1065.21 / 269.99 ms | 498.07 / 1494.25 / 516.92 ms | 687.29 / 2004.56 / 697.78 ms | **0.724** | 0.523 | 0.196 |
| `layout_stress` | 164.70 / 922.57 / 200.35 ms | 421.48 / 1161.99 / 468.03 ms | 631.33 / 1909.58 / 691.38 ms | 693.39 / 668.04 / 712.59 ms | **0.910** | 0.667 | 0.260 |
| `paint_heavy` | 212.91 / 1026.21 / 238.86 ms | 1119.77 / 2015.39 / 1164.81 ms | 1234.41 / 2245.50 / 1284.58 ms | 751.86 / 1237.61 / 759.02 ms | 1.641 | 0.907 | 0.172 |
| `browser_home_chrome` | 90.92 / 1278.10 / 102.55 ms | 679.53 / 1988.56 / 688.80 ms | 867.15 / 2348.43 / 1034.45 ms | 686.94 / 654.54 / 717.73 ms | 1.262 | 0.783 | 0.104 |

### Visual Quality & Backend Verification

| Fixture | `vulkan_backend` / `readback` (handle) | `vk == cpu_e2d` | `vk == cpu_sw` | `vk vs chrome` mean delta / RMSE | PSNR (dB) | `tol8` (%) | Ink % (`sw` / `e2d` / `vk` / `chrome`) |
|---|---|---:|---:|---:|---:|---:|---|
| `static_page` | `vulkan` / `device_readback` (`19`) | 100.00% | 95.74% | 11.89 / 36.58 | 16.86 | 79.97% | 2.93 / 3.62 / 3.62 / 18.65 |
| `layout_stress` | `vulkan` / `device_readback` (`101`) | 100.00% | 96.04% | 12.11 / 33.04 | 17.74 | 42.58% | 47.12 / 47.63 / 47.63 / 52.19 |
| `paint_heavy` | `vulkan` / `device_readback` (`872`) | 100.00% | 90.88% | 56.53 / 95.64 | 8.51 | 52.88% | 25.18 / 26.80 / 26.80 / 43.66 |
| `browser_home_chrome` | `vulkan` / `device_readback` (`1439`) | 100.00% | 98.22% | 3.04 / 19.33 | 22.40 | 93.95% | 26.86 / 26.92 / 26.92 / 26.33 |

## Visual Inspection Notes (`simple_browser_vulkan_cpu_chrome_compare.png`)

- **`browser_home_chrome`:** Visually matches Chrome closely across browser chrome toolbar, card borders, and text (`PSNR = 22.40 dB`, `tol8 = 93.95%`, `mean_delta = 3.04`).
- **`static_page`:** Text layout and typography align well (`tol8 = 79.97%`); delta comes primarily from the two SVG/image placeholder boxes in Section 2 present in Chrome (`chrome_ink_pct = 18.65%` vs `vulkan_ink_pct = 3.62%`).
- **`layout_stress`:** Nested flex and 3-column grid sections match Chrome structurally (`ink` `47.63%` vs `52.19%`), with vertical spacing offsets shifting border lines across the grid (`tol8 = 42.58%`).
- **`paint_heavy`:** Gradients, multi-layer box shadows (including `blur_r <= 0` ring shadows), and 2D/3D transforms match 100.00% between CPU and Vulkan; taller card boxes push the `backdrop-filter` row past the `720px` viewport compared to Chrome (`PSNR = 8.51 dB`, `tol8 = 52.88%`).

## Key Native AOT & Vulkan Pipeline Fixes Landed

1. **Vulkan AOT SFFI raw-pointer ABI (`src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`):** Routed `compile_spirv`, buffer upload/readback, push constants, and `readback_u32_into` through `*_raw` exports (`_rt_vulkan_*_raw` + `write_span` / `raw_alloc` / `raw_read_u32s`) under Stage-4 LLVM AOT where `[T]` maps to `SplArray*` rather than Rust tagged `RuntimeValue`.
2. **Eliminated AOT array-clone stalls & OOMs:**
   - Replaced `var surface = self.buf` / `var atlas = self.atlas_pixels` array-field clones in `backend_software.spl` and `font_renderer.spl` (gated on `rt_is_interpreter_runtime()`), eliminating 4.93 GB / ~9.7s array cloning in `cpu_e2d` and font atlas insertion.
   - Converted per-row / per-glyph framebuffer clones in `simple_web_html_layout_renderer_paint_{raster,primitives,gradients_text,layout}.spl` to in-place `*_in_place(mut out: [u32], ...)` helpers (handling both C-SIMD in-place return and interpreter slice return).
   - Fixed 7 `.pop()` `Option<T>` unwrap lowering bugs, 18 `[V; N]` global array lazy-inits (resolving a 23.2 GB `_kern_cache_clear_slot` allocation), `layout_table.spl` negative table index guard, and 17 unboxed array RMW sites (tracked in `doc/08_tracking/bug/p3_v21_pop_option_and_array_repeat_global_lowering_2026-11-30.md`).
3. **Honest Vulkan backend selection & zero-blur shadow device path:**
   - Removed the `self.owns_session` guard on lazy pipeline initialization in `backend_vulkan.spl` so shared sessions compile all device compute pipelines.
   - Dispatched `blur_r <= 0` box-shadows directly via `self.draw_rect_filled(...)` in `VulkanBackend.draw_shadow_rect` (matching `emu_draw_shadow_rect_outside` without triggering a host readback fallback on ring shadows in `paint_heavy`).
   - Updated `simple_web_layout_engine2d_fast.spl` so `selected_backend` reports `"vulkan"` when genuine `device_readback` succeeds without host fallback.
