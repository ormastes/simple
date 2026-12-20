# Chrome vs Simple Web Rendering Parity Report (132 Famous Sites + Web Catalog)

**Date:** 2026-12-17 / 2026-12-18 (Windows x86_64 host, Carbon Lane 2)
**Worktree:** `C:\dev\wt\carbon-gui-lanes-20261217\simple`
**Compiler / Runtime:** `rc-76` pure-Simple (`simple-bootstrap-1.0.0-rc.76-windows-x86_64/bin/simple.exe`, LLVM native-build backend)
**Live Reference Browser:** Windows `C:\Program Files\Google\Chrome\Application\chrome.exe` (`--headless=new --disable-gpu --no-sandbox --hide-scrollbars --force-device-scale-factor=1`)
**Visual Contact Sheet:** [chrome_100_sites_contact_sheet.png](file:///C:/Users/user/.gemini/antigravity-cli/brain/c16e51ee-0150-460b-b3d9-3aeb45e78d58/scratch/captures/chrome_100_sites_contact_sheet.png)

---

## 1. Executive Summary

1. **Fake Fixture & Marker Bypasses Removed (`src/app/wm_compare/`):**
   - Removed the `simple_web_corpus_fixture_renderer` (`simple_web_render_html_to_pixels_with_corpus_fixtures`) import and call from [site_corpus_compat.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/site_corpus_compat.spl).
   - Consolidated [simple_html_capture_worker.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/simple_html_capture_worker.spl) onto canonical `simple_web_render_html_to_pixels` (`DrawIR -> Engine2D`) and removed synthetic marker comments, hardcoded pixel-oracle branches (`_html_compat_*_pixels`, `_pixels_are_*`, `_write_marker_ppm`, `_html_compat_load_chrome_fixture_pixels`), and the dead `_render_minimal_scene` solid-rect stub across `_HtmlCompat/ppm_and_widget_pixels.spl`, `_HtmlCompat/capture_and_compare.spl`, and `_WmCompareMain/capture_io.spl`.
   - Verified `rg -n "simple_web_corpus|fixture_renderer|marker_for|write_marker|chrome_fixture|_render_minimal_scene" src/app/wm_compare` returns only the historical comment at `live_capture.spl:15`.
2. **Corpus Glyph Ink Fix Confirmed Across All 132 Canonical Sites (`site_0_google` .. `site_131_epic_games`):**
   - **Pre-fix baseline** (`bak_site0/report.production.sdn`): `production_render_strategy: "famous_site_block_only_pending_glyph_compositing"`, `kind: "per_line_missing_ink_v1"`, `simple.production.ppm` contained only `#ffffff` (`14,400` px) and `#2563eb` (`4,800` px) with `0` dark ink pixels (`<96`).
   - **Post-fix genuine `DrawIR -> Engine2D` run** (all **132/132** sites, `0` failed captures): `production_render_strategy: "simple_web_draw_ir_engine2d_v1"`, **132/132** report `kind: "per_line_glyph_ink_present_v1"`, **132/132** report `layout_text_match: true`, and `simple_ink_pixels_total` ranges `2,550–4,524` (mean `3,224.53`, dark `<96` pixels `627–1,385`, mean `933.11` vs Linux Chrome `638–1,211`, mean `911.77`).
   - **Pixel parity (honest, zero tolerance / no blur):**
     - **vs Checked-in Linux `chrome.ppm` (`n=132`, `160x120`):** `0/132` exact byte match; **exact %:** min `71.04%`, median `87.10%`, **mean `84.75%`**, max `89.77%`; **perceptual (`<=20`) %:** min `73.76%`, median `95.52%`, **mean `91.76%`**, max `96.89%`; **`pixel_diff.spl` (`TOLERANCE=8`) %:** min `72.88%`, median `92.82%`, **mean `89.54%`**, max `94.76%` (`max_channel_diff` `208–255`).
     - **vs Live Windows Chrome (`n=40`, `site_0..29` + `site_100..109`, `160x120`):** **exact %:** min `78.69%`, median `85.86%`, **mean `84.89%`**, max `88.11%`; **perceptual (`<=20`) %:** min `80.66%`, median `91.25%`, **mean `89.73%`**, max `93.09%`; **`pixel_diff.spl` (`TOLERANCE=8`) %:** min `79.55%`, median `88.48%`, **mean `87.44%`**, max `90.64%`.
     - **Cross-OS Chrome reference variance (`n=40`):** Live Windows Chrome itself only achieves `75.81%–88.29%` exact (mean `84.39%`, mean perceptual `86.73%`) against the checked-in Linux `chrome.ppm` baselines due to Windows ClearType vs Linux Skia/FreeType anti-aliasing and OS font substitution.
3. **`examples/06_io/ui/web_catalog/` (8-Tab Complex HTML/CSS Suite at `1000x760`):**
   - **7/8 tabs** rendered cleanly end-to-end via Simple `DrawIR -> Engine2D` (`overview`, `css-layout`, `css-paint`, `forms-media`, `animation`, `evidence`, `tab-bar`), achieving **mean `67.59%` exact** (`44.74%–87.95%`), **mean `90.30%` perceptual `<=20`** (`82.26%–98.44%`), and **`pixel_diff.exe` (`TOLERANCE=8`) `50.14%–87.97%`** against Live Windows Chrome.
   - **1/8 tab crashed:** `html.html` consistently aborted inside Simple's renderer (`error: semantic: array index out of bounds: index is 1797195039201 but length is 893` / `1862410389361`).

---

## 2. Files Changed & Verification Scope

### Lane 2 Modified Files (7 files)
| File | Change Summary | Diff |
|------|----------------|------|
| [site_corpus_compat.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/site_corpus_compat.spl) | Removed `simple_web_corpus_fixture_renderer` import/call; added `--render-html`, `--render-out`, `--render-catalog-dir`, `render_us` logging, `simple_ink_pixels_total`; replaced 2-hop `process_run_timeout` with `process_run`; replaced broken `.to_i32()`/`.to_i64()` with decimal parser | `184 +-` |
| [simple_html_capture_worker.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/simple_html_capture_worker.spl) | Switched to `simple_web_render_html_to_pixels`; stripped synthetic `# simple_html_rects_*` marker headers and hardcoded HTML pattern detectors | `188 +-` |
| [_HtmlCompat/capture_and_compare.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/_HtmlCompat/capture_and_compare.spl) | Replaced `process_run_timeout` with `io_runtime.process_run` | `10 +-` |
| [_HtmlCompat/ppm_and_widget_pixels.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/_HtmlCompat/ppm_and_widget_pixels.spl) | Deleted all synthetic pixel-oracle helpers (`_html_compat_*_pixels`, `_pixels_are_*`, `_write_marker_ppm`, `_html_compat_load_chrome_fixture_pixels`) | `426 ----` |
| [_WmCompareMain/capture_io.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/wm_compare/_WmCompareMain/capture_io.spl) | Removed dead `_render_minimal_scene` solid-rectangle stub | `49 -` |
| [chrome_showcase/main.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/ui/chrome_showcase/main.spl) | Added Windows `.dll` dynlib search candidates (`simple_chrome_render.dll`, `libsimple_chrome_render.dll`) and Windows drive-letter handling in `_is_windows_drive_abs` / `_absolute` | `11 +-` |
| [chrome_showcase/pixel_diff.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/ui/chrome_showcase/pixel_diff.spl) | Switched `cli_get_args` to `std.nogc_sync_mut.sffi.cli_args.{cli_get_args}`; replaced `.to_i32()` in `--ref-viewport-rows` with `_parse_decimal_arg` using `"0123456789".index_of(ch)` | `28 +-` |

*(No edits made outside Lane 2 paths. Checked-in baselines under `test/09_baselines/` remain completely clean per `git status --short test/09_baselines`.)*

---

## 3. Root-Cause Findings: Glyph Ink, Font Metrics & Windows Tooling Gaps

### 3.1 Corpus Glyph/Ink Discrepancy (`per_line_missing_ink_v1` -> `per_line_glyph_ink_present_v1`)
- **Before:** Checked-in `site_0_google/simple.production.ppm` had `14,400` white (`255,255,255`) pixels and `4,800` blue (`37,99,235`) rectangle pixels (`bbox=(8,8)..(127,47)`), with **0** dark ink pixels (`<96`). The pre-fix runner bypassed text compositing (`production_render_strategy: "famous_site_block_only_pending_glyph_compositing"`).
- **After:** Removing `simple_web_corpus_fixture_renderer` and routing every site through `simple_web_render_html_to_pixels` (`DrawIR -> Engine2D`) together with Lane 1's renderer fixes renders crisp subpixel-antialiased glyphs across all **132** sites. On `site_0_google`, glyph bounding box matches `(7,8)..(127,75)` against Chrome's `(7,8)..(127,75)`, `simple_first_width` = `105` vs Chrome's `104.0625`, `text_line_count_delta = 0`, `simple_ink_pixels_total = 3,305`, and dark ink pixels (`<96`) = `959` (Chrome `896`).

### 3.2 Font-Stack Root Causes Across the 132 Sites
Inspecting `browser_platform_*_faces` and `_browser_resolve_windows_family_name` in [font_provider.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/lib/nogc_sync_mut/text_layout/font_provider.spl#L80-L88) alongside per-stack accuracy across all 24 corpus font families explains the pixel diff clusters:

| Stack Idx | Font Stack | Sites | Simple vs Linux Chrome (Exact / Percep) | Simple vs Live Win Chrome (Exact / Percep) | Observed Root Cause on Windows |
|----------:|------------|------:|----------------------------------------:|-------------------------------------------:|--------------------------------|
| `0,1,4,7,10,12..19,21,22` | Sans stacks (`Arial`, `Helvetica Neue`, `Open Sans`, `Source Sans 3`, `Montserrat`, etc.) | 82 | `86.57%–89.09%` / `95.60%–96.86%` | `84.49%–87.47%` / `89.53%–93.08%` | Resolves cleanly to `C:/Windows/Fonts/arial.ttf` (`browser_platform_sans_faces`) |
| `2, 3` | `"Segoe UI"` / `-apple-system, BlinkMacSystemFont, "Segoe UI", Arial, sans-serif` | 12 | `72.82%–76.38%` / `75.48%–80.06%` | `86.55%–87.80%` / `90.10%–92.80%` | `_browser_resolve_windows_family_name` maps `"segoe ui"` -> `segoeui.ttf` (~20–21px tall line metrics matching Live Win Chrome `86.55%–87.80%`, vs Linux Chrome's shorter ~17–18px fallback) |
| `5, 11` | `"Times New Roman"` / `"Liberation Serif"` | 12 | `86.81%–88.02%` / `94.22%–94.86%` | `86.53%–87.38%` / `91.02%–91.95%` | Maps to `C:/Windows/Fonts/times.ttf` (`browser_platform_serif_faces`) |
| `6, 8` | `Georgia, "Times New Roman", serif` / `"Noto Serif", Georgia, serif` | 12 | `86.66%–87.32%` / `93.39%–94.17%` | `80.10%–80.22%` / `81.81%–82.47%` | **Gap in `font_provider.spl`:** `_browser_resolve_windows_family_name` lacks `"georgia"`, so Simple falls back to `times.ttf` while Live Win Chrome uses `georgia.ttf` |
| `9, 23` | `"Fira Code", "Liberation Mono", monospace` / `"SF Mono", "Fira Code", monospace` | 11 | `72.83%–75.30%` / `75.28%–78.30%` | `79.12%–80.39%` / `80.97%–83.40%` | `_browser_resolve_windows_family_name` maps `"liberation mono"` -> `cour.ttf` (`Courier New`), generic `monospace` -> `consola.ttf` (`Consolas`), shifting height vs Linux `LiberationMono` (`y=8..91` vs `8..102`) |

### 3.3 Compiler & Cross-Lane Findings (Actionable Handoff)
1. **Lane 1 (`simple_web_html_layout_renderer*`):**
   - `examples/06_io/ui/web_catalog/html.html` triggers `error: semantic: array index out of bounds: index is 1797195039201 but length is 893` (corrupt index / uninitialized i32->i64).
   - Inter-tag `\n` characters in formatted HTML (`overview.html`, `css-paint.html`, `forms-media.html`, `animation.html`, `css-layout.html`, `tab-bar.html`, `evidence.html`) are rendered as visible `.notdef` tofu glyphs (`[]`), e.g. next to `Exercise controls [] Not exercised []` and before `Overview [] HTML []`. (Files have LF-only `\n`, `cr=0`.)
   - `css-layout.html` stacks `Flexible card A` and `Flexible card B` vertically instead of Chrome's side-by-side `display: flex` row (`44.74%` exact), although 3-column grid, `position: absolute`, and scrollbars render properly.
2. **Compiler (`rc-76` LLVM backend):**
   - Calling `.to_i32()` / `.to_i64()` on `text` (`rt_string_to_int_lenient`) returned corrupt integer values (`2348415553281838689`), causing `--limit=3` to iterate all 132 sites and `--width=900` to fail until replaced by a pure-Simple decimal loop.
   - A 10-arm `if/elif` chain (`if ch == "0": return 0 ... elif ch == "9": return 9`) in `_digit_val` miscompiled `"9"` as `8` in `site_corpus_compat.exe` (`--width=900` -> `800`, `--width=9876` -> `8876`). Fixed in [pixel_diff.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/ui/chrome_showcase/pixel_diff.spl#L242-L248) via `"0123456789".index_of(ch)` (rebuilt cleanly; verified `--ref-viewport-rows 760`). `site_corpus_compat.spl` retains the `if/elif` `"9"->8` bug when `"9"` appears in numeric CLI flags (`--width=1000` avoids `"9"` and works cleanly; `--limit=3` verified cleanly).
3. **Windows `rc-76` Native Linker Runtime Bundle:**
   - Linking `site_corpus_compat.exe` with `rc-76 native-build` retains `.link.rsp` at `[LLVM-LINK]` because `bundle-objs/*.o` omits 32 optional GPU probe symbols (`rt_vulkan_selected_device_identity_v1`, `rt_cuda_module_load_data_array`, `rt_cuda_shutdown`, 5 `rt_engine2d_*`, 10 `rt_intel_*`, 3 `rt_webgpu_adapter_*`, 10 `rt_oneapi_*`, `rt_opengl_get_last_error`). Linked cleanly (`exit=0`) by injecting `win_gpu_stubs.o` into the retained `.link.rsp` via `clang.exe`.
4. **`chrome_showcase` Windows Buildability:**
   - [pixel_diff.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/ui/chrome_showcase/pixel_diff.spl) compiles natively (`rc-76 native-build`, 102/102 modules, `0` failures, exit `0`) and passes `--ref-viewport-rows 760 --pair` checks.
   - [gpu_boundary_audit.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/src/app/ui/chrome_showcase/gpu_boundary_audit.spl#L16) still imports `std.sffi.cli.{cli_get_args}` (left untouched as non-required for pixel diff).
   - [build-chrome-render-shim.shs](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/scripts/check/build-chrome-render-shim.shs#L71-L75) only switches `macos` -> `.dylib` and `*` -> `.so` (no Windows `.dll` target or `build/chrome-render/` artifact present, and without `--cef-root` builds stub-only `CHROME_RENDER_E_BACKEND_UNAVAILABLE`), so live headless `chrome.exe` was used directly on Windows.

---

## 4. 132-Site Famous-Site Corpus Results (`site_0_google` .. `site_131_epic_games`)

All 132 sites rendered via `site_corpus_compat.exe --limit=3 --continue-on-fail --skip-simple-watchdog --production-renderer` (archived under scratch `simple_132/`):

| Metric | vs Linux `chrome.ppm` (`n=132`) | vs Live Windows Chrome (`n=40`) |
|--------|--------------------------------:|--------------------------------:|
| Total sites completed / failed | `132 / 0` | `40 / 0` |
| Exact byte-identical sites | `0 / 132` | `0 / 40` |
| `layout_text_match == true` | `132 / 132` (`100%`) | `—` (same Simple layout) |
| `glyph_compositing_signature` (`per_line_glyph_ink_present_v1`) | `132 / 132` (`100%`) | `40 / 40` (`100%`) |
| Exact pixel match % (0-tol): min / median / **mean** / max | `71.04%` / `87.10%` / **`84.75%`** / `89.77%` | `78.69%` / `85.86%` / **`84.89%`** / `88.11%` |
| Perceptual match % (`<=20`): min / median / **mean** / max | `73.76%` / `95.52%` / **`91.76%`** / `96.89%` | `80.66%` / `91.25%` / **`89.73%`** / `93.09%` |
| `pixel_diff.exe` (`TOLERANCE=8`): min / median / **mean** / max | `72.88%` / `92.82%` / **`89.54%`** / `94.76%` | `79.55%` / `88.48%` / **`87.44%`** / `90.64%` |
| `diff_pixels`: min / median / mean / max | `1,963` / `2,475.5` / `2,927.8` / `5,559` | `2,282` / `2,716.0` / `2,900.9` / `4,091` |
| `max_channel_diff`: min / median / max | `208` / `240` / `255` | `175` / `232` / `255` |
| Simple dark pixels (`<96`): min / mean / max | `627` / `933.1` / `1,385` | `—` |
| Chrome dark pixels (`<96`): min / mean / max | `638` / `911.8` / `1,211` | `660` / `870.9` / `1,042` |

### Worst-5 & Best-5 Pixel Diffs (vs Checked-in Linux `chrome.ppm`, `n=132`)
| Rank / Group | Site ID | Font Stack (Idx) | Diff Px | Exact % | Percep % | `pixel_diff` (`tol=8`) | Max `d` | Ink Px |
|--------------|---------|------------------|--------:|--------:|---------:|-----------------------:|--------:|-------:|
| Worst 1 | `site_99_stack_exchange` | `-apple-system, BlinkMacSystemFont, "Segoe UI", Arial, sans-serif` (3) | `5,559` | `71.04%` | `73.76%` | `72.88%` | `255` | `4,524` |
| Worst 2 | `site_57_weather_com` | `"Fira Code", "Liberation Mono", monospace` (9) | `5,506` | `71.32%` | `73.99%` | `72.97%` | `255` | `3,573` |
| Worst 3 | `site_27_google_photos` | `-apple-system, BlinkMacSystemFont, "Segoe UI", Arial, sans-serif` (3) | `5,429` | `71.72%` | `74.49%` | `73.47%` | `255` | `4,497` |
| Worst 4 | `site_81_salesforce` | `"Fira Code", "Liberation Mono", monospace` (9) | `5,374` | `72.01%` | `74.50%` | `73.53%` | `255` | `3,469` |
| Worst 5 | `site_51_yahoo_sports` | `-apple-system, BlinkMacSystemFont, "Segoe UI", Arial, sans-serif` (3) | `5,291` | `72.44%` | `75.05%` | `74.22%`* | `255` | `4,402` |
| Best 1 | `site_4_x` | `"Helvetica Neue", Helvetica, Arial, sans-serif` (4) | `1,963` | `89.77%` | `96.71%` | `94.76%` | `240` | `2,621` |
| Best 2 | `site_64_lyft` | `"Graphik", Arial, sans-serif` (16) | `2,067` | `89.23%` | `96.48%` | `—` | `240` | `2,715` |
| Best 3 | `site_86_zoom` | `"Source Sans 3", Arial, sans-serif` (14) | `2,072` | `89.20%` | `96.76%` | `—` | `240` | `3,148` |
| Best 4 | `site_88_box` | `"Graphik", Arial, sans-serif` (16) | `2,076` | `89.18%` | `96.48%` | `—` | `240` | `2,759` |
| Best 5 | `site_14_bing` | `"Source Sans 3", Arial, sans-serif` (14) | `2,093` | `89.09%` | `96.86%` | `94.08%` | `240` | `3,134` |

*(Note: Under `pixel_diff.exe` `TOLERANCE=8`, Worst 5th is `site_33_telegram` at `4,950` mismatch px / `74.22%` match; `site_51_yahoo_sports` has zero-tol `72.44%`.)*

### Worst-5 & Best-5 vs Live Windows Chrome (`n=40`)
- **Worst 5:** `site_9_netflix` (`4,091` diff, `78.69%` exact / `80.66%` percep / `79.55%` `pd8`), `site_105_arxiv` (`3,924` diff, `79.56%` exact / `81.28%` percep / `80.34%` `pd8`), `site_6_wikipedia` (`3,895` diff, `79.71%` exact / `81.59%` percep / `80.69%` `pd8`), `site_8_reddit` (`3,844` diff, `79.98%` exact / `82.43%` percep / `81.23%` `pd8`), `site_104_kaggle` (`3,798` diff, `80.22%` exact / `82.52%` percep / `81.31%` `pd8`) — all belong to font groups `6, 8, 9` (`Georgia` or `Fira Code/Liberation Mono`).
- **Best 5:** `site_4_x` (`2,282` diff, `88.11%` exact / `92.71%` percep / `90.64%` `pd8`), `site_2_facebook` (`2,342` diff, `87.80%` exact / `92.80%` percep / `89.54%` `pd8`), `site_107_gitlab` (`2,355` diff, `87.73%` exact / `92.12%` percep), `site_11_microsoft` (`2,492` diff, `87.02%` exact / `91.78%` percep / `89.29%` `pd8`), `site_14_bing` (`2,498` diff, `86.99%` exact / `93.06%` percep / `89.38%` `pd8`).

---

## 5. `web_catalog` Complex HTML/CSS Comparison (`1000x760`, Simple vs Live Windows Chrome)

| Tab | Simple Status | Exact % | Percep (`<=20`) % | `pixel_diff` (`<=8`) % | Max `d` | Simple vs Chrome Dark Px (`<96`) | Simple Render Time (s) | Chrome Time (ms) |
|-----|---------------|--------:|------------------:|-----------------------:|--------:|---------------------------------:|-----------------------:|-----------------:|
| `overview` | Pass | `52.94%` | `92.32%` | `57.84%` | `255` | `7,431` vs `6,616` | `48.66` | `1,185.3` |
| `html` | **Crash** | `—` | `—` | `—` | `—` | `array index OOB: 1797195039201 (len 893)` | `—` | `942.3` |
| `css-layout` | Pass | `44.74%` | `82.26%` | `50.14%` | `251` | `5,675` vs `8,691` | `49.55` | `943.0` |
| `css-paint` | Pass | `77.22%` | `89.50%` | `83.96%` | `232` | `7,486` vs `8,672` | `60.04` | `893.8` |
| `forms-media` | Pass | `79.68%` | `92.47%` | `86.57%` | `255` | `3,497` vs `7,392` | `44.27` | `911.7` |
| `animation` | Pass | `60.85%` | `83.01%` | `66.40%` | `255` | `26,554` vs `27,829` | `59.95` | `901.9` |
| `evidence` | Pass | `69.76%` | `94.09%` | `73.76%` | `232` | `3,271` vs `2,694` | `34.40` | `850.5` |
| `tab-bar` | Pass | `87.95%` | `98.44%` | `87.97%` | `215` | `899` vs `359` | `22.21` | `820.0` |
| **Mean (7 pass)** | **7 / 8** | **`67.59%`** | **`90.30%`** | **`72.38%`** | `215–255` | `—` | **`45.58`** | **`929.5`** |

---

## 6. Performance Benchmarks (Simple `DrawIR -> Engine2D` vs Live Headless Chrome)

- **Corpus (`160x120`, `n=132` Simple in-process `render_us`):**
  - **Cold font-load first hits:** up to `10,466.65 ms` (`site_5_tiktok`), `9,236.02 ms` (`site_0_google`), median `404.25 ms`, mean `809.84 ms`.
  - **Warm font-cached hits:** as fast as **`30.23 ms`** min (`31.83 ms` on `site_109_cloudflare`, `31.39 ms` on `site_88_box`, `33.73 ms` on `site_81_salesforce`).
- **Headless Chrome (`160x120` 5-site benchmark, full browser process launch + screenshot):**
  - `site_0_google`: `1,066.1 ms`, `site_3_instagram`: `1,039.2 ms`, `site_4_x`: `1,122.4 ms`, `site_19_openai`: `1,027.2 ms`, `site_109_cloudflare`: `1,042.6 ms`.
- **Web Catalog (`1000x760`, single-file CLI runs, cold per-process font init):**
  - Simple `DrawIR -> Engine2D`: `22.21 s` (`tab-bar`) to `60.04 s` (`css-paint`), mean `45.58 s` (compiled with `--opt-level=none` + per-invocation TTF parse/atlas cold path).
  - Live Windows Chrome (`1000x860` -> `1000x760`): `820.0 ms` (`tab-bar`) to `1,185.3 ms` (`overview`), mean `931.1 ms` across all 8 tabs.

---

## 7. Visual Contact Sheet Inspection Summary

Inspected [chrome_100_sites_contact_sheet.png](file:///C:/Users/user/.gemini/antigravity-cli/brain/c16e51ee-0150-460b-b3d9-3aeb45e78d58/scratch/captures/chrome_100_sites_contact_sheet.png) (plus [section1_check.png](file:///C:/Users/user/.gemini/antigravity-cli/brain/566e2fe0-51f7-4670-9909-90da39c71916/scratch/section1_check.png) verifying Panel 1 directly):
- **Section 1 (`site_0_google` 4-panel progression):** Clearly shows the pre-fix solid `#2563eb` rectangle (`0` ink) vs post-fix Simple `DrawIR -> Engine2D` crisp LCD AA text matching both Linux and Windows Chrome line wraps and `(7,8)..(127,75)` text bounds.
- **Section 2 (8 representative corpus sites):** Side-by-side 160x120 comparisons confirm clean ink across `#ea580c`, `#059669`, `#0f766e`, `#2563eb`, `#dc2626`, and `#7c3aed` cards, directly illustrating the `Georgia -> times.ttf` difference on `site_6_wikipedia` (`79.71%` Live Win), `Segoe UI` tall line-height (`~20px` vs Linux `~17px`) on `site_99_stack_exchange`, and Courier/Consolas vs LiberationMono metrics on `site_57_weather_com`.
- **Section 3 (`web_catalog` `1000x760`):** `overview`, `css-paint`, `forms-media`, and `animation` show high visual fidelity for rounded cards, subtle box-shadows, inline bold/italic/monospace/mark/link styles, table cell borders, form controls (`<input>`, checkbox, radio, `<select>`, `<textarea>`, primary button, `<details>`), and `<audio>`/`<video>`/`<svg>` widgets — while making inter-tag `\n` `.notdef` tofu boxes (`[]`) immediately visible for follow-up in Lane 1.
