# Simple Browser, Studio UI, and Media Asset Production Plan — Carbon Edition

15 December 2026 KST · Source baseline `ormastes/simple` `release/1.0.0` at `d76bcb30f138` (`d76bcb30f138cd9d5e224712c0f5d9b5a31bf112`, updated from initial `f00d48516421` audit) · Carbon Edition Execution & Architecture Plan

> **Companion Carbon Plans & Normative Guides (`release/1.0.0`):**
> - **Browser Vulkan Beauty, Hardening & Agent CLI Replan:** [simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md](web_browser/simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md)
> - **Browser Phase 3 Bug & TODO Closure Plan:** [simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md](web_browser/simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md)
> - **Mandatory Visual Entrypoints:** [gui_guide.md](../../07_guide/ui/gui_guide.md) (20-Point Rubric) · [icon_guide.md](../../07_guide/ui/icon_guide.md) (10-Point Rubric)
> - **Media & Carbon Pack Policy:** [format_policy.sdn](../../../config/media/format_policy.sdn) · [carbon_lib_packs.sdn](../../../config/build/carbon_lib_packs.sdn)
> - **SPipe Prerequisite Suite:** [Local Research](../../01_research/local/studio_web_gui_media_assets_carbon.md) · [Domain Research](../../01_research/domain/studio_web_gui_media_assets_carbon.md) · [Feature Reqs](../../02_requirements/feature/studio_web_gui_media_assets_carbon.md) · [NFRs](../../02_requirements/nfr/studio_web_gui_media_assets_carbon.md) · [Architecture](../../04_architecture/ui/studio_web_gui_media_assets_carbon.md) · [Detail Design](../../05_design/ui/studio_web_gui_media_assets_carbon.md) · [GUI Design](../../05_design/ui/studio_web_gui_media_assets_carbon_gui.md) · [TUI Design](../../05_design/ui/studio_web_gui_media_assets_carbon_tui.md) · [System Test Plan](../sys_test/studio_web_gui_media_assets_carbon.md) · [Agent Tasks](../agent_tasks/studio_web_gui_media_assets_carbon.md)

---

## 1. Product Decisions and Live `release/1.0.0` Reconciliation (`d76bcb30f138`)

Use one image loading and decoding pipeline for Simple Browser, GUI widgets, window chrome, and installed icons. Accept transparent GIF icons and full-alpha JPEG XL icons. Keep image variants and their theme mappings behind stable icon IDs. Implement the JPEG XL pixel decoder in Pure Simple with a scalar reference (`PureSimpleScalar`), a production SIMD route (`PureSimpleSimd`), and complete programmable-compute routes (`FullGpuDecode`) on Vulkan, CUDA, and Metal. On a supported GPU, the full route runs from compressed bytes to a device-resident image (`readback_bytes == 0`). For tiny icons, the automatic route chooses the fastest verified path, often a warm cache or CPU SIMD.

Apply shared layout, icon, and theme work before app-specific visual changes. Qualify every shipped GUI surface against the **30-Point Carbon Rubric** (`gui_guide.md` §7 + `icon_guide.md` §7), then its 24-bit TUI companion using shared theme tokens and terminal CSS. Reconcile browser engine, animation, and Phase 3 bug/TODO closures against the Wave 8 baseline (`BVLQ-W1..W4` closed on `NVIDIA GB10` Linux `aarch64`, multi-OS `BVLQ-W5..W6` 400/1,600-slot sweeps in external CI scope).

Move approved icon artwork and large UI media into separate publisher repositories (`ormastes/simple-studio-icons`, `ormastes/simple-ui-assets`, `ormastes/simple_registry`) distributed as `simple-spk-archive/1` (`tar` + `gzip`) packages. The main Simple repository owns rendering semantics, media code, built-in procedural fallback icons, and SPM integration so clean offline installs launch with 100% essential-icon coverage and stay well inside `scripts/check/check-tree-size-push.shs`.

| Live `release/1.0.0` (`d76bcb30f138`) Evidence | Reconciled Implementation Consequence |
|---|---|
| `src/lib/common/image/image_info.spl` recognizes JPEG XL raw (`0xFF 0x0A`) & container (`ftyp`/`jxlc`/`jxlp`) headers and probes color profiles. `src/lib/common/image/image_decode.spl` omits `gif` & `jxl`, and `test/01_unit/lib/common/image/browser_image_decode_dispatch_spec.spl` expects `image/gif` to return `""` / `"unsupported content type"`. | Reuse metadata & header-first budget admission (`BROWSER_MAX_IMAGE_PIXELS = 131072`). Add GIF87a/89a + JPEG XL Modular RGBA pixel decoders, extend `ImageDecodeRequest`/`ImageDecodeResult`, and retain negative tests for invalid GIF/JXL signatures and over-budget headers. |
| `config/media/format_policy.sdn` (`2026-12-06`) marks `jxl` as `decode=false, research_experimental, review_required` and omits `gif` completely. | Add a `gif` row (`pure_simple`, `scalar+simd`, `W3C GIF89a`) and advance `jxl` capabilities (`scalar+simd+gpu_full`) strictly as each profile earns physical conformance receipts. |
| `src/lib/common/ui/app_icon_registry.spl` holds 46 apps + 8 alias groups + 31 actions; `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl` draws 46 apps + 17+ actions; `src/app/liquid_showcase/theme_scale_matrix.spl` audits 7 themes + 46 apps; `llm_dashboard` already claims `tui_badge: "Ld"`. | Expand cleanly behind the compatibility boundary to **60 apps** (including 2-Circle Ice Man marks `oo`, `*o`, `^o`, `8_`, `Lo` for `loader` fixing the `Ld` collision), **216 Action/Category IDs**, **26 Batch-3 aliases**, and **66 fail-closed third-party trademark rights-holds**. |
| `src/app/browser/vulkan_direct_present_lane.spl` & `render_lane.spl` implement Wave 8 (`REQ-SBVP-025..028`): Tier-4 `gpu_paint_direct_present` zero-readback on `NVIDIA GB10`, `BrowserChromeLayout`, `browser_detect_execution_mode`, and M1 85-slot Chrome 159 pairing. Phase 3 closure plan tracks 41 browser bug candidates & 47 TODOs (`BVLQ-W5..W6` 400/1,600-slot multi-OS CI pending). | Unify media codec execution receipts with the 4-tier browser provenance contract (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`). Keep Phase 3 bug/TODO receipts separate and explicit. |
| `src/app/pkg/archive_descriptor.spl` enforces `simple-spk-archive/1` (`tar` + `gzip`, `metadata/package.sdn` first entry). `src/lib/common/ui/theme_html/theme_showcase.html` & `simple_default.css` still contain a single `<img>` placeholder, a `Steve Jobs` quote, and `-apple-system` / `BlinkMacSystemFont` font stacks. | Correct v1 draft defects: use `simple-spk-archive/1` (`tar`+`gzip`) instead of `.zip` for SPM asset packs, replace `theme_showcase.html` `<img>` with `<picture>` (JXL/SVG/PNG), remove third-party quotes/trademarked font stacks, and export `--app-content-well` + OFL fonts + `prefers-reduced-motion`. |

---

## 2. Format and Icon Delivery Contract

| Artwork or source | Accepted use | Fallback and behavior |
|---|---|---|
| SVG or existing procedural vector (`studio_icon_renderer.spl`) | Preferred editable master for Studio marks and small action glyphs (`16/20/24 px`). Semantic fill, stroke, and material come from Studio tokens (`liquid_*`, `aqua_*`). Admit safe static SVG subset for packaged icons. | Built-in procedural core icon or vetted static PNG poster at identical intrinsic bounds. |
| GIF87a and GIF89a, `image/gif` | Static or animated palette image. Honor transparent color index, local/global palettes, 4-pass interlace, subframes, GCE delay timing (`10 ms` units), Netscape loop count, and disposal (`0..3`). Binary transparency only. | Validated poster (`frame 0`) when paused, hidden, offscreen, or under `prefers-reduced-motion`; same poster if animation validation fails. |
| JPEG XL, `image/jxl` | Prefer **lossless JPEG XL Modular with alpha** for polished raster marks, gradients, and AA edges; support VarDCT and animated frames within advertised profile. | Static PNG poster for critical icons; HTML `<picture>` fallback; built-in procedural vectors when optional pack/decoder is absent. |
| PNG | Static alpha fallback, small essential rasters, and deterministic pixel comparison oracle. | Built-in geometric silhouette + accessible label if resource absent. |

### Asset Selection, Animation & Pixel Ownership
- Manifest entries bind canonical `icon_id`, `variant_role`, `format`, `master_px`, `intrinsic_px`, `density`, `playback_policy`, `alt_text`, `sha256`, `license`, and `author`.
- Extend `common.image` with `ImageDecodeRequest` (immutable bytes, `max_pixels`, `max_decoded_bytes`, `frame_intent`, `output_format`, `color_space`, `scope_id`, `theme_gen`, `device_gen`, cancellation) and `ImageDecodeResult` (metadata, CPU pixel or GPU texture lease, alpha mode, `ImageExecutionReceipt`). `decode_image_to_argb_bounded` wraps the same semantic core synchronously.
- Straight samples are retained for pixel oracle comparison; Engine2D premultiplies once at the rendering boundary. Use tile/row scratch to avoid full-frame FP32 intermediates on SDR 8-bit display paths.

---

## 2.5 Carbon 30-Point Studio Icon, Optical & Accessibility Contract

All Studio icons and browser/desktop chrome MUST pass the **30-Point Carbon Rubric** (`20` criteria in `gui_guide.md` §7 + `10` criteria in `icon_guide.md` §7, every item `>= 9.0/10` and `0` P0/P1 defects via direct `read_file` PNG inspection):

1. **82% Keyline Grid & Multi-Scale Ladder:**
   - Containerized plates at `64x64` (`52x52` safe area, `6px` margin), `48x48` (`40x40` safe area, `4px` margin), and `32x32` (`26x26` safe area, `3px` margin) using 4 optical keylines (`Circle` `38px`, `Square` `34x34`, `Portrait` `30x38`, `Landscape` `38x30` at `64px`).
   - **Integer-Snapped Small Masters (`16 / 20 / 24 px`):** Containerless toolbar/tab/sidebar glyphs (`24px` -> `1.5px` strokes on `20x20`; `20px` -> `1.25–1.5px` on `16x16`; `16px` -> strictly `1.0px` integer H/V strokes on `12x12` with `>= 1px` gap; zero fractional blur).
2. **Material Physics (`liquid` vs `aqua`) & `110°` Studio Lighting:**
   - **`liquid` (`liquid_dark`, `liquid_light`):** G2 superellipse `|x/r|^4.2 + |y/r|^4.2 = 1` (`n=4.2`, `r=22.5%`); confined `6–7px` window / `1.5px` icon Snell meniscus (`ior=1.48`, `0px` interior shift over the `82%` glyph zone) + Schlick Fresnel top rim.
   - **`aqua` (`aqua_light`, `aqua_dark`):** Micro-satin rounded square (`r=18.5%`, `bevel=0px`, `ior=1.000`, `dispersion=0px`), dual hairline satin border, machined `1px` top catchlight.
   - **`110°` Key Light & `<= 14%` Gradient Discipline:** 2-stop vertical plate gradient strictly `<= 14.0%` lightness delta (`<= 0.05` relative luminance spread). **Banned:** 45–50% white glossy horizon splits and blinding `#FFFFFF` dark-mode plates.
3. **5 Studio Color Families & Contrast Floor:**
   - `Prism Azure`, `Obsidian Graphite`, `Emerald Sage`, `Solar Amber`, and `Prism Violet`.
   - Enforce **WCAG AAA (`>= 7.0:1`)** for `glyph_hex` and **WCAG AA (`>= 4.5:1`)** for `accent_hex` against both plate stops across all 4 core themes (`liquid_dark/light`, `aqua_light/dark`) plus `fluid_light/dark` and `aetheric_dark`.
4. **60-App Catalog, 2-Circle Ice Man Marks, 216 Actions, 26 Batch-3 Aliases & 66 Rights-Holds:**
   - **60 Apps:** Expands the 46 baseline apps in `app_icon_registry.spl` to 60 canonical entries, adding the **2-Circle Ice Man Brand Marks** (`iceman` -> `"oo"`, `iceman_spark` -> `"*o"`, `iceman_crest` -> `"^o"`, `iceman_link` -> `"8_"`, `loader` -> **`"Lo"`**, explicitly fixing the `"Ld"` badge collision with `llm_dashboard`).
   - **216 Action/Category IDs:** Expands the 31 baseline actions (17 prioritized core) to 216 categorized action IDs across navigation, tabs, security, file/edit, media, VCS, debug, AI, SPM, and window controls.
   - **26 Batch-3 Aliases:** Extends `app_icon_canonical_id()` with 26 Batch-3 alias mappings on top of the 8 existing groups.
   - **66 Fail-Closed Trademark Rights-Holds:** Hard compile/runtime guard blocking third-party OS/vendor trademarks and banned trade dress (Apple Finder two-tone smiling face replacing `desktop_chrome.spl:505` with File Vault, Safari tick-ring compass, App Store `A`, Siri orb, SF Symbols dotted names, traffic lights, Genie warp, macOS/Windows/Chrome/Siri/Copilot proprietary marks).

---

## 3. Pure Simple JPEG XL Decoder (`common.image` & `gc_async_mut.gpu`)

*(Preserves core pipeline: Container/Codestream -> Entropy/rANS/Prefix -> Modular MA/RCT/Palette/Squeeze -> VarDCT LF/HF -> Gaborish/EPF/Splines/Noise -> XYB/ICC Output Image across CPU Scalar, CPU SIMD x86/Arm/RVV, Vulkan SPIR-V, CUDA Driver/Graphs + Vulkan external-memory interop, and Metal MSL.)*

---

## 3.5 Carbon Library Pack Boundaries & Four-Tier GPU/Browser Provenance

### Carbon Pack Ownership (`config/build/carbon_lib_packs.sdn`)
Every edit in `src/lib/` MUST respect the 16-pack acyclic DAG enforced by `scripts/build/build-carbon-libs.shs --check-versions` and keep git tree churn within `scripts/check/check-tree-size-push.shs` (`CFG_TOL_PERMILLE = 15`):

| Carbon Pack | Version / ABI | Root & Deps | Owned Studio/Media Modules |
|---|---|---|---|
| `simple_common` | `2.9.0` (`abi 2.9`) | `src/lib/common` (deps: `none`, **100% freestanding**) | `image_info`, `image_decode`, `gif_decode`, `jxl_*` scalar/SIMD, `ImageDecodeRequest`, `app_icon_registry` (60/216/26/66), `wm_theme_css`, `theme_html`, `liquid_glass_optical`, `spring` |
| `simple_nogc_sync_mut` | `1.41.0` (`abi 1.41`) | `src/lib/nogc_sync_mut` (`deps: simple_common + nogc_*_immut/async`) | `studio_icon_renderer` (Engine2D), `studio_chrome_primitives`, `GzipPackageStreamV1` (`simple-spk-archive/1` tar+gzip) |
| `simple_gc_async_mut` | `2.2.0` (`abi 2.2`) | `src/lib/gc_async_mut` (`deps: simple_common + gc_async_immut`) | `engine2d` Vulkan/CUDA/Metal compute backends, `browser_session_loading` (`_store_image_response`) |

### Unified Codec Receipts & Browser 4-Tier Provenance
| Codec Execution Mode | Browser Presentation Tier (`render_lane.spl`) | Display Readback & Release Credit |
|---|---|---|
| `PureSimpleScalar` | `software` (`BROWSER_GPU_TIER_SOFTWARE`) | CPU pixels; deterministic pixel oracle; `0` GPU release credit |
| `PureSimpleSimd` | `cpu_paint_vulkan_present` (`BROWSER_GPU_TIER_CPU_UPLOAD`) | CPU SIMD decode + upload; `0` GPU release credit |
| `HybridGpu` | `gpu_paint_diag_readback` (`BROWSER_GPU_TIER_GPU_READBACK`) | Correctness diagnostic oracle only (`readback_bytes > 0`); excluded from smoothness timing |
| `FullGpuDecode` (`Vulkan` / `CUDA` / `Metal`) | `gpu_paint_direct_present` (`BROWSER_GPU_TIER_GPU_DIRECT`) | Device-resident decode & presentation (`readback_bytes == 0`, software ICDs excluded, counts toward GPU release) |

---

## 4. Decode Performance, Memory & Release Evidence

- Warm prepared-icon lookup: `p95 <= 0.25 ms`; header-first budget enforcement (`max_pixels`, `max_decoded_bytes`) prior to allocation.
- CPU SIMD JXL: `>= 1.5x` median over scalar (`>= 2.0x` kernel target; mature `p95 <= 1.25x` tuned `libjxl`).
- Full-GPU 4K/8K/batched JXL: `>= 2.0x` steady-state over best CPU SIMD with `0` routine full-frame readback.
- Motion & UI frame pacing: `p95 <= 16.7 ms` at 60 Hz (`>= 99%` deadlines met; `8.33 ms` separate 120 Hz budget); `200`-cycle memory soak within `max(16 MiB, +5%)`.
- Non-media CLI/GUI startup stays lazy (`0` eager GPU/codec init).

---

## 5. Separate Asset Repositories & SPM Distribution

- Repositories: `ormastes/simple` (code + fallbacks + `<= 25` M0 fixtures), `ormastes/simple-studio-icons` (`@ormastes/studio-icons`), `ormastes/simple-ui-assets` (`@ormastes/ui-assets`), `ormastes/simple_registry`.
- **Packaging (`simple-spk-archive/1`):** Uses `tar` + `gzip` validated by `src/app/pkg/archive_descriptor.spl` (`metadata/package.sdn` first entry, zero `.zip` assumptions), SHA-256 registry snapshot verification, `--frozen --registry-lock` offline replay, atomic staging, and generation rollback.

---

## 6. Professional Web, Theme, GUI and TUI

- Browser JS/animation monotonic clock (CSS transitions/keyframes, WAAPI, scroll timelines, `rAF`, animated GIF/JXL), retained DrawIR, and 100+ real public domains paired against Chrome `159+` (preserving 400/1,600-slot and 24h soak campaigns).

---

## 6.5 Shared Studio Chrome, Web `<picture>` & 24-Bit TUI CSS Contract

1. **Golden Layering Law (`gui_guide.md` §2):** Floating peripheral chrome uses max 1 blur pass; `--app-content-well` (code, docs, sheets, browser viewports, terminal buffers) stays `>= 97–100%` opaque with `0px` backdrop blur.
2. **`BrowserChromeLayout` (`interactive_shell.spl`):** `4px` base grid, `36px` 50-tab/pinned strip, `44px` unified toolbar, `painted_bounds == hit_bounds`, overflow collapse before URL truncation, origin lock during permission prompts/fullscreen, and all 8 widget states.
3. **Closed-Form Analytical DHO Springs (`spring.spl`) & Adaptive Scrim:** `85–115 ms` press/hover, `140–165 ms` tab pill, `160–185 ms` panels, `<= 60 ms` reduced-motion, `$C^1$` `spring_retarget`, `0%` color overshoot, and `liquid_solve_adaptive_scrim` (`>= 7.0:1` focal contrast over extreme backdrops).
4. **HTML `<picture>` & Studio CSS (`theme_showcase.html`, `simple_default.css`):** Progressive `<picture>` (`image/jxl` -> `image/svg+xml` -> `image/png`), bundled SIL OFL fonts (`Inter`, `Plus Jakarta Sans`, `Noto Sans`, `JetBrains Mono`, `Noto Sans Mono`, zero `-apple-system` or `Steve Jobs` strings), `--app-content-well`, and `@media (prefers-reduced-motion: reduce)`.
5. **Deterministic 24-Bit TUI CSS Token Export (`wm_theme_css.spl`):** Maps `--wm-*` / Studio tokens and `app_icon_tui_badge_ansi` (`2` printable ASCII cells, zero tofu) across `TrueColor -> 256 -> 16 -> mono`.

---

## 7. Ownership, Delivery Order & Exit Gates

| Phase | Deliverables & Owner | Exit Gate |
|---|---|---|
| `0 • Inventory & Fixtures` | Lock `ImageDecodeRequest`, `format_policy.sdn`, `60/216/26/66` registry contract, SPipe prerequisites, and 100+ live URLs. | Source/pack baseline, valid PNG control, negative GIF/JXL capability controls, zero rights-hold collisions. |
| `1 • Transparent Icons on Common Path` | `gif_decode.spl`, Pure-Simple scalar JXL Modular RGBA, `theme_showcase.html` `<picture>`, `simple_default.css` OFL, offline SPM `tar+gzip` pilot. | Browser & GUI draw transparent GIF & lossless JXL vs pixel oracle; `Lo`/`Ld` unique; `--frozen` offline install + rollback PASS. |
| `2 • Complete CPU Decode & SIMD` | Full JXL Modular + VarDCT + color/animation; x86/Arm/RVV SIMD; 60-app/216-action multi-scale sheets & 24-bit TUI CSS. | SIMD conformance & paired `libjxl` benchmarks; Carbon 30/30 visual audit (`>= 9.0/10`); TUI 4-mode degradation PASS. |
| `3 • Vulkan, CUDA & Metal Full-Device Routes` | Full-GPU JXL (`Vulkan` SPIR-V, `CUDA` Graphs/interop, `Metal` MSL) + `gpu_paint_direct_present` zero-readback + 100-domain browser gate. | Physical GPU receipts (`readback_bytes == 0`), crossover routing verified, 100+ domains paired with Chrome. |
| `4 • Asset Split & All-App Rollout` | Migrate external `@ormastes/studio-icons` & `@ormastes/ui-assets` shards, verify `check-tree-size-push.shs` & `build-carbon-libs.shs --check-versions`. | 100% essential-cohort & >= 80% broad catalog coverage; zero startup network dependency. |
| `5 • Release Lock & Multi-OS Polish` | 3-OS (`Linux`, `Windows`, `macOS`) + SimpleOS QEMU captures, 400/1,600-slot sweeps, 24h soak, `/verify STATUS: PASS`. | Signed release packet with zero P0/P1/trademark/provenance defects. |

---

## 8. Execution & Delivery Receipt (2026-12-15)

- **Wave 1 (`release/1.0.0` PR #17571, MERGED `3d55928d307c3c087ad4d461b293a3a75a483f00`):**
  - Pure-Simple bounded `GIF87a/89a` LZW + lossless Modular `JPEG XL` decode (`gif_decode.spl`, `jxl_decode.spl`, `image_request.spl`, `image_decode.spl`, `image_info.spl`, `format_policy.sdn`), `60`-app/`31`-action/`216`-ID Studio icon catalog v2 w/ `66` trademark holds (`studio_icon_catalog_v2.spl`, `studio_icon_renderer.spl`), offline SDN manifest store (`icon_asset_pack.spl`), Web `<picture>` emitter (`icon_web_picture.spl`), 9-mode 24-bit TrueColor TUI CSS (`tui_theme_css.spl`), and `4` Pure-Simple Engine2D proof PNG sheets (`Carbon 30/30 PASS`).
- **Wave 2 (`work/studio-web-gui-media-carbon-phase2-20261215` -> `release/1.0.0` PR #2):**
  - Clean-room SIL OFL `theme_showcase.html` `<picture>` + `< 6 KB` (`6110 B`) `simple_default.css` (`--app-content-well`, `backdrop-filter: none;`, `prefers-reduced-motion`).
  - `simple-spk-archive/1` offline `.spk` builder & `--frozen --registry-lock` atomic installer with rollback (`icon_spk_archive.spl`).
  - 4-tier JXL Browser/GPU provenance mapper, `<= 64 px` / software-ICD exclusion crossover router, and 4-wide SIMD YCoCg/premultiply row kernels (`jxl_execution_router.spl`).
  - Non-breaking 60-app `audit_studio_icon_catalog_v2_60()` + `search_studio_catalog_v2_cached()` (`theme_scale_matrix.spl`) and Ice Man / Batch-2 Studio compositor motifs (`desktop_chrome.spl`), SPipe `5/5` + unit `4/4` + Aqua 10-point `5/5`.
