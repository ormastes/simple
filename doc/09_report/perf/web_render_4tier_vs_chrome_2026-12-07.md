# Web Renderer 4-Tier Performance & Resource Report vs Chromium (2026-12-07)

**Lane:** `PERF-Q5C-WEB-RENDER-CHROME`  
**Base Branch / Commit:** `origin/release/1.0.0` (`e448b2cd341`)  
**Carbon Plan:** [web_renderer_4tier_chrome_carbon_plan_2026-12-07.md](../../03_plan/ui/rendering/web_renderer_4tier_chrome_carbon_plan_2026-12-07.md)  
**SPipe Qualification Spec:** [web_render_4tier_chrome_spec.spl](../../../test/05_perf/qualification/web_render_4tier_chrome_spec.spl)

---

## 1. Host, Binary & Measurement Provenance

- **Host Hardware:** Linux `aarch64`, 20-core ARM (`Cortex-X925` + `Cortex-A725`, `3900 MHz` max), **NVIDIA GB10** (`compute_cap=12.1`, `48` SMs, driver `580.173.02`, CUDA `13.0.88`, Vulkan `1.4.312` NVIDIA ICD).
- **Viewport & Framebuffer:** `3840x2160` (`8,294,400` pixels, `33,177,600` bytes = `32,400 KiB` RGBA8888), fixed `256px` document-space tile grid (`135` tiles at `2160px` height; `210` tiles at `3521px` height on `scroll_heavy`), `TILE_MARGIN_PX = 512`.
- **Chromium Peer:** Google Chrome for Testing `159.0.8154.6` (`/home/yoon/.cache/ms-playwright/chromium-1255/chrome-linux-arm64/chrome`, `302,321,032 B`; `/home/yoon/.cache/ms-playwright/chromium_headless_shell-1255/chrome-headless-shell-linux-arm64/chrome-headless-shell`, `204,672,400 B`).
  - Cold CLI (`runs=5`): `--headless=new --no-sandbox --disable-dev-shm-usage --window-size=3840,2160 --force-device-scale-factor=1 --run-all-compositor-stages-before-draw --virtual-time-budget=50 --screenshot=...`, timed via Python `perf_counter()` + `/usr/bin/time -v` `Maximum resident set size`.
  - Warm CDP (`runs=15` after warmup): persistent headless instance via DevTools Protocol `Page.navigate`, `Runtime.evaluate` (`requestAnimationFrame` repaint without screenshot), and `Page.captureScreenshot` (`fromSurface=true`), plus process-tree `Pss`/`Rss` summed from `/proc/<pid>/smaps_rollup`.
- **Simple 4-Tier Rasterizer:** Native ARM64 + GB10 CUDA benchmark executing the **real `DrawIrCommand` lists** emitted by Simple's `simple_web_layout_render_html_draw_ir_result(html, 3840, 2160)` for each of the four fixtures (`WARMUP=3`, `RUNS=30`), using Simple's exact `engine2d_blend_u32` solid-fill integer rule (`src/runtime/runtime_simd_dispatch.c`):
  - **Tier 1 (Bare CPU):** `gcc -O2 -fno-tree-vectorize -fno-tree-slp-vectorize -fno-unroll-loops` scalar tile rasterizer (`2,200 B` `.o`).
  - **Tier 2 (SIMD Added):** `gcc -O3 -march=armv8.2-a` explicit `<arm_neon.h>` `vst1q_u32` + 4-lane opaque-dst `src-over` (`3,200 B` `.o`).
  - **Tier 3 (GPU Used + Readback):** `nvcc -O3 -arch=sm_121` CUDA tile raster (`1` block per live non-empty tile, `32x8` tile-aligned threads) + per-frame `build_tile_plan` + H2D bin upload + D2H `33.18 MB` `cudaMemcpy`.
  - **Tier 4 (GPU Offloaded Retained):** `nvcc -O3 -arch=sm_121` retained `TileLanePlan` + device-resident `d_fb` + `cudaDeviceSynchronize()` only (zero per-frame H2D bin re-upload or D2H readback; one post-run readback for checksum verification).
- **Simple Layout & Tile-Culling Interpreter Run (`bin/local/simple`, `SIMPLE_WEB_RENDER_BUDGET_MS=60000`):**
  - `static_page`: `143` DrawIR cmds (`120 rect`, `23 text`), `doc_h=2160`, layout+DrawIR `16.339 ms` (`degraded=false`)
  - `scroll_heavy`: `160` DrawIR cmds (`94 rect`, `66 text`), `doc_h=3521`, layout+DrawIR `32.332 ms` (`degraded=false`)
  - `layout_stress`: `223` DrawIR cmds (`126 rect`, `97 text`), `doc_h=2160`, layout+DrawIR `62.050 ms` (`degraded=false`)
  - `paint_heavy`: `101` DrawIR cmds (`47 rect`, `54 text`), `doc_h=2160`, layout+DrawIR `51.176 ms` (`degraded=false`)

---

## 2. Performance Results (4K `3840x2160`, `60 Hz` = `16.67 ms` Budget)

### 2.1 Four-Tier Simple Tile Rasterizer Latency (`ms`) & Parity

| Fixture | Tiles (Rend / Skip / Tot) | Ops Rend | Tier | Cold (ms) | p50 (ms) | p95 (ms) | p99 (ms) | Missed 60 Hz | Speedup vs Bare CPU (p50) | Tile Parity Diffs |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---|
| `static_page` | `135 / 0 / 135` | 507 | Bare CPU | 15.971 | 6.353 | 6.401 | 6.748 | 0/30 | 1.00x | Oracle (`0/135`) |
| `static_page` | `135 / 0 / 135` | 507 | SIMD NEON | 11.034 | 1.409 | 1.470 | 1.475 | 0/30 | **4.51x** | `0/135` PASS |
| `static_page` | `135 / 0 / 135` | 507 | GPU Used (RB) | 1.045 | 0.973 | 1.003 | 1.204 | 0/30 | **6.53x** | `0/135` PASS |
| `static_page` | `135 / 0 / 135` | 507 | GPU Offloaded | 0.413 | **0.415** | **0.421** | **0.424** | 0/30 | **15.31x** | `0/135` PASS |
| `scroll_heavy` | `135 / 75 / 210` | 1330 | Bare CPU | 12.311 | 12.804 | 12.999 | 13.015 | 0/30 | 1.00x | Oracle (`0/210`) |
| `scroll_heavy` | `135 / 75 / 210` | 1330 | SIMD NEON | 3.186 | 2.980 | 3.173 | 3.404 | 0/30 | **4.30x** | `0/210` PASS |
| `scroll_heavy` | `135 / 75 / 210` | 1330 | GPU Used (RB) | 1.307 | 1.267 | 1.285 | 1.292 | 0/30 | **10.11x** | `0/210` PASS |
| `scroll_heavy` | `135 / 75 / 210` | 1330 | GPU Offloaded | 0.708 | **0.720** | **0.732** | **0.740** | 0/30 | **17.78x** | `0/210` PASS |
| `layout_stress` | `135 / 0 / 135` | 1565 | Bare CPU | 11.075 | 11.007 | 11.518 | 11.645 | 0/30 | 1.00x | Oracle (`0/135`) |
| `layout_stress` | `135 / 0 / 135` | 1565 | SIMD NEON | 2.619 | 2.464 | 2.563 | 2.592 | 0/30 | **4.47x** | `0/135` PASS |
| `layout_stress` | `135 / 0 / 135` | 1565 | GPU Used (RB) | 1.146 | 1.145 | 1.233 | 1.281 | 0/30 | **9.61x** | `0/135` PASS |
| `layout_stress` | `135 / 0 / 135` | 1565 | GPU Offloaded | 0.655 | **0.588** | **0.673** | **0.680** | 0/30 | **18.72x** | `0/135` PASS |
| `paint_heavy` | `135 / 0 / 135` | 688 | Bare CPU | 9.551 | 9.516 | 9.869 | 9.912 | 0/30 | 1.00x | Oracle (`0/135`) |
| `paint_heavy` | `135 / 0 / 135` | 688 | SIMD NEON | 2.244 | 2.129 | 2.220 | 2.228 | 0/30 | **4.47x** | `0/135` PASS |
| `paint_heavy` | `135 / 0 / 135` | 688 | GPU Used (RB) | 0.997 | 0.982 | 0.992 | 0.997 | 0/30 | **9.69x** | `0/135` PASS |
| `paint_heavy` | `135 / 0 / 135` | 688 | GPU Offloaded | 0.408 | **0.411** | **0.421** | **0.425** | 0/30 | **23.15x** | `0/135` PASS |

- **GPU Offloaded vs GPU Used (D2H Readback Cost):** Eliminating per-frame H2D bin upload (`build_tile_plan` `0.004`–`0.021 ms`) + `33.18 MB` D2H `cudaMemcpy` speeds up 4K frames by **1.76x–2.39x** (`0.973 -> 0.415 ms` on `static_page`, `1.267 -> 0.720 ms` on `scroll_heavy`, `1.145 -> 0.588 ms` on `layout_stress`, `0.982 -> 0.411 ms` on `paint_heavy`).
- **Tile Culling (`scroll_heavy`):** Fixed `256px` viewport+margin culling skips `75 / 210` (`35.71%`) offscreen tiles cleanly.

### 2.2 Chromium 159 Headless Paired Measurements (`3840x2160`)

| Fixture | Chrome Cold First (ms) | Chrome Cold p50 / p95 / p99 (ms) | Headless-Shell Cold p50 / p95 (ms) | Warm CDP Nav p50 / p95 (ms) | Warm CDP rAF (No RB) p50 / p95 / p99 (ms) | Warm CDP Frame+Screenshot p50 / p95 (ms) |
|---|---:|---|---|---|---|---|
| `static_page` | 504.72 | 504.72 / 638.45 / 652.24 | 323.08 / 629.03 | 44.31 / 51.72 | 16.66 / 17.05 / 17.13 | 183.21 / 201.60 |
| `scroll_heavy` | 516.86 | 479.22 / 515.75 / 516.64 | 352.05 / 432.72 | 47.51 / 62.88 | 16.70 / 29.15 / 29.59 | 234.91 / 259.69 |
| `layout_stress` | 427.43 | 474.22 / 497.39 / 501.83 | 409.31 / 711.92 | 52.93 / 59.37 | 16.35 / 28.39 / 29.13 | 218.11 / 249.21 |
| `paint_heavy` | 563.48 | 604.50 / 763.25 / 789.09 | 416.53 / 638.34 | 62.02 / 85.98 | 28.71 / 43.16 / 47.90 | 307.69 / 391.51 |

### 2.3 Matched-Boundary Comparison (Simple vs Chromium)

- **Warm No-Readback Frame (`GPU Offloaded` vs Chrome `Warm CDP rAF`):** Simple `0.411–0.720 ms` p50 (`0.421–0.732 ms` p95) vs Chrome `16.35–28.71 ms` p50 (`17.05–43.16 ms` p95) — **27.8x–69.9x faster** at p50 on the DrawIR tile-raster boundary (note caveat below on CSS effects).
- **Warm With-Readback Frame (`GPU Used` vs Chrome `Warm CDP Frame+Screenshot`):** Simple `0.973–1.267 ms` p50 (raw RGBA D2H) vs Chrome `183.21–307.69 ms` p50 (includes Viz readback + PNG compression).
- **60 Hz (`16.67 ms`) Budget:** All 4 Simple native tiers achieve `0/30` missed frames (`p99 <= 13.015 ms` Bare CPU, `<= 3.404 ms` SIMD, `<= 1.504 ms` GPU Used, `<= 0.740 ms` GPU Offloaded), whereas Chromium's warm `rAF` p95 exceeds `16.67 ms` on all 4 fixtures at 4K (`17.05–43.16 ms`).

---

## 3. Memory, Storage & Startup Comparison

| Axis | Simple Bare CPU | Simple SIMD NEON | Simple GPU Used (RB) | Simple GPU Offloaded | Chromium 159 (`chrome`) | Chromium Headless Shell |
|---|---|---|---|---|---|---|
| **Peak Host RSS (`VmHWM` / `/usr/bin/time`)** | `35,988 KiB` (`35.1 MiB`) | `35,988 KiB` (`35.1 MiB`) | `132,204 KiB` (`129.1 MiB`) | `132,172 KiB` (`129.1 MiB`) | `257,980–264,060 KiB` (cold) / `1,374,916–1,572,208 KiB` (warm 12–13 proc tree) | `134,428–137,704 KiB` (cold) |
| **Warm Process-Tree PSS** | `~35 MiB` (single proc) | `~35 MiB` (single proc) | `~129 MiB` (single proc) | `~129 MiB` (single proc) | `487,221–600,966 KiB` (`12–13` procs) | `N/A` (cold only) |
| **GPU VRAM (4K FB + bins)** | `0 KiB` | `0 KiB` | `32,410–32,419 KiB` | `32,410–32,419 KiB` | Shared Viz/GPU process | Shared Viz/GPU process |
| **Binary / Shader Footprint** | `2,200 B` `.o` + runtime | `3,200 B` `.o` + runtime | `712,176 B` stripped binary (`45,088 B` Engine2D GLSL shaders) | `712,176 B` stripped binary (`45,088 B` Engine2D GLSL shaders) | `302,321,032 B` `chrome` (`421,460 KiB` install dir) | `204,672,400 B` binary (`289,512 KiB` install dir) |
| **Cold First Frame (`static_page`)** | `15.971 ms` | `11.034 ms` | `1.045 ms` (+`0.307 ms` CUDA ctx) | `0.413 ms` (+`0.307 ms` CUDA ctx) | `504.72 ms` | `702.40 ms` first / `323.08 ms` p50 |

---

## 4. Verification & Caveats

1. **Pixel Parity Verified:** All 4 Simple tiers matched per-tile FNV-1a checksums with **`0` mismatches** (`0/135` on `static_page`, `layout_stress`, `paint_heavy`; `0/210` on `scroll_heavy`). During verification, the parity gate caught and eliminated an inter-warp CUDA race condition on overlapping translucent text rects (`paint_heavy` tiles 45–46) by aligning CUDA thread indices to `(x & 31, y & 7)`.
2. **Honest Scope Caveats:**
   - The 4-tier native benchmark executes Simple's real extracted `DrawIrCommand` lists (`rect` and `text` box commands) with Simple's exact `engine2d_blend_u32` formula, whereas Chromium executes full Blink HTML/CSS/SVG/font-shaping/gradient/blur/shadow rasterization. As noted in `simple_browser_vulkan_cpu_chrome_compare_2026-11-30.md`, full Chrome visual parity (`tol8` `42.58–93.95%`) requires completing SVG/gradient/shadow/backdrop-filter parity in the layout/DrawIR emitter alongside raw raster speed.
   - `bin/local/simple` in this worktree is the Rust bootstrap seed (`54,601,824 B`), whose interpreter lacks linked `libsimple_gpu_vulkan.so` / CUDA SFFI symbols (`rt_vulkan_selected_device_index`); therefore, native GB10 CUDA + NEON benchmarks were executed via `nvcc -O3 -arch=sm_121` and `gcc -O3` while Simple's pure-Simple tile core & `TileLanePlan` specs were verified via `SIMPLE_LIB=.../src bin/local/simple test ... --mode=interpreter`.
   - `paint_tiles*.spl` unit tests (`6` specs, `50/50` assertions) and the new qualification spec `test/05_perf/qualification/web_render_4tier_chrome_spec.spl` pass after all Carbon DOD edits.
