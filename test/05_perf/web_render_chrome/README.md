# Chrome vs Simple Web Renderer Performance Comparison

Benchmark harness comparing the Simple web renderer against Chrome across four
HTML fixtures: static page, scroll-heavy, layout-stress, and paint-heavy.

## NFR 2B Requirements

- Simple p95 frame time must stay under **16.7 ms** for 60 Hz scroll targets.
- Chrome comparison reports must include **pixel compatibility** and **timing status**.
- Reports include `simple_vs_chrome_ratio`, pixel diff/hash, and PASS/WARN/FAIL.

## File Structure

```
test/perf/web_render_chrome/
  fixtures/
    static_page.html     — headings, paragraphs, images, cards
    scroll_heavy.html    — 20-section scrolling page with mixed content
    layout_stress.html   — nested flex/grid, tables, absolute positioning
    paint_heavy.html     — gradients, shadows, transforms, backdrop-filter
  artifacts/             — generated at runner time (not committed)
    chrome_<fixture>.json
    simple_<fixture>.json
  chrome_runner.spl      — Chrome DevTools Protocol fixture runner
  simple_runner.spl      — Simple renderer fixture runner
  trace_normalizer.spl   — Merge artifacts into normalized records
  report_spec.spl        — BDD spec: shape, threshold math, NFR 2B assertions
  README.md
```

## Running

```bash
bin/simple test test/perf/web_render_chrome/report_spec.spl
bin/simple run test/perf/web_render_chrome/simple_runner.spl
bin/simple run test/perf/web_render_chrome/chrome_runner.spl
bin/simple run test/perf/web_render_chrome/trace_normalizer.spl
```

## Status Thresholds

| Metric | PASS | WARN | FAIL |
|---|---|---|---|
| simple_frame_ms p95 | <= 15.0 ms | <= 16.7 ms | > 16.7 ms |
| simple_vs_chrome_ratio | <= 1.5x | <= 2.0x | > 2.0x |
| pixel_match_pct | >= 99% | >= 95% | < 95% |
| source == "synthetic" | always PENDING | | |

## Report Fields

`fixture`, `simple_frame_ms`, `chrome_frame_ms`, `simple_vs_chrome_ratio`,
`pixel_hash_simple`, `pixel_hash_chrome`, `pixel_match_pct`,
`parse_ms`, `style_ms`, `layout_ms`, `paint_ms`, `composite_ms`, `present_ms`,
`chrome_fps`, `chrome_dropped_frames`, `chrome_gpu_raster_ms`, `chrome_memory_mb`,
`source` (`"synthetic"` or `"measured"`), `status` (`PASS`/`WARN`/`FAIL`/`PENDING`).

## Promoting to Measured

Artifacts start as `source: "synthetic"` — spec accepts PENDING (no fake greens).
To promote: wire the DevTools bridge in `chrome_runner.spl` and the renderer
pipeline in `simple_runner.spl`, then set `source: "measured"` in the JSON.

## macOS Apple M4 Verification (2026-12-09, TODO 870)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`, load `6.68 7.85 9.03`).
- **Simple binary:** `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple` SHA-256 `bc6068dd8e4f4866c314325dcef9c1d40d5e4d87a0cb2e4f2ab81f621107d4ec`.
- **`test/05_perf/web_render_chrome/chrome_vs_simple_spec.spl`:** `17 passed, 0 failed` (`outcome=OK`, `21469ms`) under `simple_test_runner --mode=interpreter --no-session-daemon`.
- **Native Engine2D Web 800x600 parity (`tmp/w3_metal_native_verify`, SHA-256 `4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`, `libspl_metal.dylib` `07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`):**
  - Software (`CpuBackend.read_pixels()`, 3 runs): `sw_med = 588 / 576 / 765 us` (median `588 us`).
  - Metal (`MetalBackend.read_pixels_with_source()`, 3 runs, `0` mismatches, `device_readback`): `metal_med = 28700 / 29642 / 27956 us` (median `28700 us`, `48809 permille` — dominated by `rt_u32s_from_raw` 8B-per-pixel `SplArray` marshalling on readback).
- **Remaining TODO 870 gaps:** Head-to-head live Chrome vs Simple HTML capture on macOS (`chrome_vs_simple_spec.spl` validates the Chrome pipeline record schema without launching external `chrome`), FreeBSD guest binary, and Windows host/wine execution remain unrun on this host.
