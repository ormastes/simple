<!-- codex-design -->
# Agent Tasks: DirectX / 2D / Web / GUI / Chrome Parity & Acceptance Closure (Wave 6 — 9 Parallel Carbon Lanes)

**Status:** Wave 6 (`W6-CARBON`) Active / 2026-12-05
**Base Branch:** `release/1.0.0` (`cbae78de1f4`)
**Owner Scope:** Pure-Simple SFNT Windows line metrics, Windows form-control face metrics, `ui.web` Option 1 package-authoritative CSS split (`< 350 KiB`), zero-regression CPU hotloop DOD cleanup across 8 baselined hotpath modules, and cross-environment 2D/Web/GUI acceptance closure.

## 1. Carbon DOD & Architecture Principles Applied

1. **Table-Driven SFNT & Face Metrics (Zero Hardcoded Guessing):** Read Windows `OS/2.usWinAscent` / `usWinDescent` (`USE_TYPO_METRICS` bit 7 unset) via a dedicated `sfnt_blob_win_line_metric_units(blob)` helper only on Windows font paths while preserving Linux/macOS `hhea`/`Typo` behavior; key Windows `arial.ttf` / `consola.ttf` form-control `xAvgCharWidth` / bbox metrics cleanly alongside Liberation/DejaVu/Helvetica/Menlo.
2. **Package-Authoritative CSS Decomposition (`ui.web` Option 1):** Move theme paint rules out of monolithic `html.spl`/`html_css.spl` into `config/themes/**` (`glass_dark`, `fluid_dark`, `fluid_light`), keep pure structural Bug L3 rules in `generate_package_authoritative_css`, extract fallback legacy CSS into `html_css_legacy.spl` so every `ui.web/html*.spl` module stays strictly `< 350 KiB` (`358,400 B`).
3. **Hotloop DOD Elimination (`cpu_lane_hotloop_new == 0`):** Replace per-position `.substring(...)` scans with bulk slice/byte idioms where safe and explicitly document irreducible structural walks with `# cpu-lane-loop-ok: <reason>`, preserving exact baseline counts (`new == 0`, `stale == 0`) without touching `cpu_lane_hotloop_baseline.txt`.
4. **Honest Cross-Environment Acceptance:** Never forge hardware passes or duplicate existing FreeBSD/Metal/Linux/QEMU specs; unify checked-in environment contracts alongside live host checks in `cross_env_2d_web_gui_acceptance_spec.spl`.

## 2. Wave 5 Baseline Metrics (`900x760`, `device_scale=1`, `cpu_simd`, Pure-Simple SFNT)

| Metric | Wave 5 Observed Baseline |
|---|---|
| Chrome catalog pixel diff | `overview` `2.35%`, `html` `4.56%`, `css-layout` `5.52%`, `css-paint` `6.77%`, `forms-media` `5.82%`, `animation` `6.01%`, `evidence` `1.53%`, `tab-bar` `0.41%` (`worst=6.77%`) |
| `ui.web` module sizes | `html.spl` `550,956 B`, `html_css.spl` `369,885 B` (both `> 358,400 B`), `html_modern_preview.spl` `194,032 B` |
| `check-cpu-hotloop-idiom.shs` | `baselined=141`, `current=246`, **`new=105`**, `stale=0`, `ok=false` |

## 3. Coordination, Stop Guards & Disjoint File-Ownership Matrix

- **Merge Owner / Final Reviewer:** Coordinator + mandatory higher-model review (`enter_plan_mode`) before commit/PR onto `release/1.0.0`.
- **Stop Guard:** Max 6 verify/fix cycles; zero `pass_todo`, zero `expect(true).to_equal(true)`, zero weakened tolerances, zero lowered Chrome resolution; NEVER mutate `D:\dev\simple*` or `build/lib/spl_fonts.dll`.

| Agent | Focus | Exclusive Owned Files | Target Gate / New Hotloops Eliminated |
|---|---|---|---|
| **Agent 1** | Chrome SFNT Windows line metrics | `src/lib/common/encoding/sfnt_kern.spl`, `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`, `test/01_unit/lib/common/encoding/sfnt_win_line_metrics_spec.spl` | `consola.ttf` `OS/2 win` `[1884, 514, 0, 2048]`; fixes `+1px/line` cascade on 6/8 pages |
| **Agent 2** | Windows form-control face metrics | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl` | Windows `arial.ttf`/`consola.ttf` `<input>`/`<textarea>` widths on `forms-media` |
| **Agent 3** | `ui.web` Option 1 + `< 350 KiB` split | `src/app/ui.web/html.spl`, `src/app/ui.web/html_css.spl`, `src/app/ui.web/html_css_legacy.spl`, `config/themes/{aetheric_dark,glass_dark,fluid_dark,fluid_light}/**`, `test/01_unit/app/ui/web_theme_css_authority_spec.spl` | All 10 UI/theme specs pass; all `html*.spl` `< 350 KiB` |
| **Agent 4** | Hotloop Lane A | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` | `-41` new (`new=0`, `stale=0`) |
| **Agent 5** | Hotloop Lane B | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_layout.spl`, `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_compose_support.spl` | `-16` new (`new=0`, `stale=0`) |
| **Agent 6** | Hotloop Lane C | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl` | `-14` new (`new=0`, `stale=0`) |
| **Agent 7** | Hotloop Lane D | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl` | `-11` new (`new=0`, `stale=0`) |
| **Agent 8** | Hotloop Lane E | `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`, `src/lib/gc_async_mut/gpu/engine2d/backend_emu.spl`, `src/os/compositor/compositor_engine2d.spl` | `-23` new (`new=0`, `stale=0`) |
| **Agent 9** | Cross-env 2D/Web/GUI acceptance | `test/03_system/acceptance/cross_env_2d_web_gui_acceptance_spec.spl` | Unified cross-env contract + live host checks (`PASS`) |

## 4. Observed Results

### Chrome 8-Page Catalog Pixel Diff (`900x760`, `device_scale=1`, `cpu_simd`, Pure-Simple SFNT)

| Page | Wave 5 (%) | Wave 6 (%) | Delta |
|---|---:|---:|---:|
| `overview` | `2.35%` | `1.96%` | `-0.39%` |
| `html` | `4.56%` | `3.91%` | `-0.65%` |
| `css-layout` | `5.52%` | `4.97%` | `-0.55%` |
| `css-paint` | `6.77%` | `5.77%` | `-1.00%` |
| `forms-media` | `5.82%` | `5.21%` | `-0.61%` |
| `animation` | `6.01%` | `5.48%` | `-0.53%` |
| `evidence` | `1.53%` | `1.53%` | `0.00%` |
| `tab-bar` | `0.41%` | `0.41%` | `0.00%` |
| **Worst** | **`6.77%`** | **`5.77%`** | **`-1.00%`** |

- Integrated geometry diff (`check-chrome-layout-geometry-diff.shs --pages "overview tab-bar evidence forms-media"`): `pages=4`, `PASS — 138 element(s) compared, 84 mismatched` (`forms-media` mismatches cut from `96` to `68`, `input`/`textarea` `dw=0`).

### CPU Hotloop Gate (`check-cpu-hotloop-idiom.shs`)

- `cpu_lane_hotloop_baselined=141`, `cpu_lane_hotloop_current=141`, **`cpu_lane_hotloop_new=0`**, **`cpu_lane_hotloop_stale=0`**, **`cpu_lane_hotloop_ok=true`** (all `+105` new violations across the 8 hotpath files resolved cleanly by Agents 4–8).

### Per-Agent Verified Counts

- **Agent 1 (`sfnt_kern.spl`, `font_renderer.spl`, `sfnt_win_line_metrics_spec.spl`):** `sfnt_win_line_metrics_spec.spl` **4/4**, `staged_run_cache_spec.spl` **13/13**, `font_cjk_fallback_spec.spl` **4/4**, `html_compat_geometry_probe_spec.spl` **1/1** (`win_gap` DirectWrite formula verified across 10 Windows fonts).
- **Agent 2 (`simple_web_html_layout_renderer_layout_text.spl`):** `wm_showcase_session_capture_spec.spl` **12/12**, `form_control_ua_font_spec.spl` **4/4**, `form_control_widget_box_spec.spl` **12/12**, `forms-media` `input`/`textarea` `dw=0`. Note: Linux-hardcoded width specs (`form_control_authored_size_chrome159_spec.spl` `6/7`, `form_control_frame_metrics_chrome159_spec.spl` `7/11`) lack `linux_faces()` guards on `182`/`185` constants.
- **Agent 3 (`ui.web` Option 1 split — cleanly deferred, 0 edits):** Stopped at Stop Guard because editing `config/themes/fluid_{dark,light}/base.css` to satisfy `simple_gui_liquid_theme_rendering_spec.spl:69-73` alters `source_manifest_sha256` checked against tracked `src/lib/common/ui/generated/fluid_{light,dark}_theme_snapshot.spl` in `theme_package_spec.spl` & `css_liquid_theme_e2e_spec.spl`.
- **Agents 4–8 (Hotloops):** `cpu_lane_hotloop_new=0, stale=0, ok=true`; `wm_showcase_session_capture_spec.spl` **12/12**, `wm_pixel_consistency_spec.spl` **19/19**, `dom_incremental_damage_and_string_spec.spl` **10/10**, `simple_web_backdrop_admission_spec.spl` **3/3**, `backend_software_*` **46/46**, `emu_blur_rect_*` **2/2**, `compositor_engine2d_surface_spec.spl` **10/10**.
- **Agent 9 (`cross_env_2d_web_gui_acceptance_spec.spl`):** `cross_env_2d_web_gui_acceptance_spec.spl` **7/7**, `gpu_backend_portability_acceptance_spec.spl` **5/5** (honest CUDA/Metal hardware skips on Windows host), `directx_native_readback_spec.spl` **1/1**, `gui_web_2d_directx_env_spec.spl` **2/2**.

