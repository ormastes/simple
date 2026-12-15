# Local Research — Studio Web, GUI, Media & Assets (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138cd9d5e224712c0f5d9b5a31bf112` (`d76bcb30f138`)  
**Date:** 2026-12-15 (KST)  
**Scope:** Local audit of image metadata/decode, media format policy, Studio icon registry & renderer, theme scale matrix, packaging archive descriptors, BrowserSession image dispatch, and v1 HTML/CSS/packaging defects.

---

## 1. Image Metadata & Pixel Dispatch (`src/lib/common/image/`)

### 1.1 `src/lib/common/image/image_info.spl`
- **Capabilities present:**
  - `image_is_tiff`, `tiff_image_info`, `image_is_jpeg`, `image_is_jpeg_xl`, `jpeg_xl_image_info` (lines 83–308).
  - Recognizes both raw JPEG XL codestreams (`0xFF 0x0A`) and ISOBMFF-style container signatures (`00 00 00 0C 'JXL ' 0D 0A 87 0A`), parsing `ftyp`, `jxlc` (full codestream), and `jxlp` (partial codestream) boxes and extracting dimensions via small/large size headers.
  - Color profile inspection (`detect_image_color_profile_info`, `jpeg_xl_color_profile_info`, `apply_detected_image_color_profile_to_rgba`) checks ICC signatures and marks non-default JXL structured color as `structured-color-nondefault-pending` (lines 454–646).
- **Gaps:**
  - No GIF87a (`GIF87a`) or GIF89a (`GIF89a`) signature or Logical Screen Descriptor probe in `image_info.spl`.
  - Metadata-only probing returns `ImageInfo.supported = true` for JXL headers even though pixel decode is absent; callers must not confuse metadata support with decoded pixel support.

### 1.2 `src/lib/common/image/image_decode.spl` & `browser_session_loading.spl`
- **Capabilities present:**
  - `image_decoder_format`, `image_format_label`, `image_signature_valid`, and `decode_image_to_argb_bounded` currently route `png`, `jpeg`, `webp`, `svg`, `qoi`, `bmp`, `pnm`, `jpegls`, and `dng` under a caller-supplied `max_pixels` ceiling.
  - `src/lib/gc_async_mut/web/browser_session_loading.spl` (`_store_image_response`, lines 790–843) resolves MIME type via `image_decoder_format`, validates magic bytes via `image_signature_valid`, enforces `BROWSER_MAX_IMAGE_PIXELS` (`131072`) and `BROWSER_MAX_IMAGE_RESOURCES`, and stores `SimpleOsHostGpuImageResource`.
- **Gaps & pinned negative:**
  - `image_decoder_format("image/gif")` and `image_decoder_format("image/jxl")` both return `""`.
  - `decode_image_to_argb_bounded` returns `Err("image format is unsupported")` for `"gif"` and `"jxl"`.
  - `test/01_unit/lib/common/image/browser_image_decode_dispatch_spec.spl` (lines 67, 86, 133–136) currently asserts that `image/gif` is unsupported (`"image load error: unsupported content type"`). Adding GIF pixel decode requires updating that positive assertion while retaining negative controls for malformed GIF bytes/signatures.
  - Synchronous `DecodedImage` (`pixels: [u32]`, `width: i32`, `height: i32`) has no animation frame list, disposal/delay metadata, GPU texture lease, or execution-mode receipt (`PureSimpleScalar` / `PureSimpleSimd` / `HybridGpu` / `FullGpuDecode`).

---

## 2. Media Format Policy (`config/media/format_policy.sdn`)

- **Current rows (`schema: "simple.media-format-policy/v1"`, dated `2026-12-06`):**
  - `png`, `apng`, `jpeg`, `jpegls`, `qoi`, `bmp`, `pnm`, `svg`: `impl_kind=pure_simple`, `patent_decision=approved`, `release_channel=stable`.
  - `webp`: `decode=true`, `impl_kind=pure_simple`, `patent_decision=review_required`, `release_channel=experimental`.
  - `jxl` (line 44): `encode=false`, `decode=false`, `impl_kind=research_experimental`, `targets=scalar+simd`, `patent_decision=review_required`, `release_channel=experimental`, `spec_source="ISO/IEC 18181"`.
  - **Missing entry:** `gif` (`GIF87a/GIF89a`) has no row in `format_policy.sdn`.
- **Consequence:** Add a `gif` row (`decode=true`, `impl_kind=pure_simple`, `targets=scalar+simd`, `spec_source="W3C GIF89a"`) and update `jxl` targets/capabilities (`scalar+simd+gpu_full`) strictly as each profile achieves conformance receipts.

---

## 3. Studio Icon Registry, Renderer & Theme Scale Matrix

### 3.1 `src/lib/common/ui/app_icon_registry.spl`
- **Capabilities present:**
  - Pure `common.ui` freestanding module (zero OS/IO/FFI imports).
  - Defines `AppIconKeyline` (`Circle`, `Square`, `Portrait`, `Landscape`), `AppIconFamily` (`PrismAzure`, `ObsidianGraphite`, `EmeraldSage`, `SolarAmber`, `PrismViolet`), `AppIconThemeStyle` (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`), `46` app icon specs (`app_icon_all_specs`, lines 180–237), `8` canonical alias groups (`app_icon_canonical_id`, lines 239–256), `31` action specs (`app_icon_action_specs`, lines 289–322), and `app_icon_tui_badge_ansi` (lines 324–335).
- **Gaps & defects identified for Carbon expansion:**
  - Currently holds `46` apps and `31` actions (whereas the Carbon catalog contract scales to **60 apps** including the **2-Circle Ice Man Brand Marks** `oo`, `*o`, `^o`, `8_`, `Lo`, **216 Action/Category IDs**, and **26 Batch-3 aliases**).
  - **Collision:** `llm_dashboard` uses `tui_badge: "Ld"` (line 198). Any new `loader` app using `"Ld"` would collide; Carbon fixes this by reserving `"Ld"` for `llm_dashboard` and assigning `"Lo"` to `loader`.
  - **Missing programmatic rights-hold guard:** Clean-room bans exist in prose (`icon_guide.md` §6) and `theme_scale_matrix.spl` checks a small subset, but `app_icon_registry.spl` lacks a fail-closed 66-entry third-party trademark rights-hold table.

### 3.2 `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl`
- **Capabilities present:**
  - Implements the 5-layer Studio container stack (`umbra` + `contact` shadow, 2-stop vertical plate `<= 14%`, `1px` outer border, `1px` `110°` top specular rim + confined `liquid` `1.5px` meniscus, foreground vector motif) across `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark` via `Engine2D`.
  - Renders integer-snapped toolbar actions (`16/20/24 px`) via `_sc` / `_stroke_px`.
- **Gaps:**
  - Covers the 46 baseline app motifs and ~23 action branches; needs motif dispatchers for the 14 expansion apps (including 2-Circle Ice Man brand marks) and the full 216-ID action/category hierarchy, plus pack-backed SVG/JXL/PNG poster lookup before procedural fallback.

### 3.3 `src/app/liquid_showcase/theme_scale_matrix.spl`
- **Capabilities present:**
  - Audits all 7 Studio themes (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`, `fluid_light`, `fluid_dark`, `aetheric_dark`), verifies `<= 14%` vertical plate delta, checks `liquid_wcag_contrast_milli` (`>= 7000` focal / `>= 4500` accent), renders a sample strip in `Engine2D` software mode, and caches catalog search results in `BoundedByteLruCache` with BMH search (`bmh_search_text`).
- **Gaps:**
  - Hardcoded to `46` apps and `17` core actions; needs expansion checks for `60` apps (including `Lo`/`Ld` uniqueness), `216` action/category IDs, `26` Batch-3 aliases, and `66` trademark rights-holds.

---

## 4. Packaging & v1 Draft Defects (`src/app/pkg/` & `src/lib/common/ui/theme_html/`)

### 4.1 `src/app/pkg/archive_descriptor.spl` & v1 ZIP Defect
- **Observed live code:** `validate_package_archive_descriptor` (lines 35–60) enforces `metadata/package.sdn` as entry 0 (`simple-package/1`), `archive.format = "simple-spk-archive/1"`, `archive.container = "tar"`, and `archive.compression = "gzip"` (implemented by `src/app/pkg/archive.spl` and `archive_stream_writer.spl` via `gzip_compress` / `GzipPackageStreamV1`).
- **v1 defect:** Any earlier draft assumption of `.zip` containers for SPM asset packs contradicts the live `simple-spk-archive/1` (`tar` + `gzip`) pipeline. Asset packs MUST use `simple-spk-archive/1` (`tar` + `gzip`) and `PackageDescriptorVariant` (`compiler_abi: None`, `runtime_abi: None`, `plugin_abi: None`, `phase: None`) with SHA-256 registry verification.

### 4.2 `src/lib/common/ui/theme_html/theme_showcase.html` & `simple_default.css` (v1 HTML/CSS Defects)
- **Observed live defects:**
  1. `theme_showcase.html` line 45 embeds a third-party attribution quote (`— Steve Jobs`) and line 162 uses a plain `<img src="data:image/svg+xml,...">` placeholder rather than a progressive `<picture>` element (`<source type="image/jxl">`, `<source type="image/svg+xml">`, `<img src="...png">`).
  2. `simple_default.css` line 32 sets `--font-family-sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;`, which violates `gui_guide.md` §3/§5 (must use bundled SIL OFL fonts `"Inter"`, `"Plus Jakarta Sans"`, `"Noto Sans"`, `"JetBrains Mono"`, `"Noto Sans Mono"` with zero Apple/proprietary stack names) and omits `--app-content-well` (`0px` blur, `>= 97–100%` opaque) and `@media (prefers-reduced-motion: reduce)` CSS rules.
  3. `src/lib/common/ui/wm_theme_css.spl` exposes `--wm-bg`, `--wm-fg`, `--wm-accent`, `--wm-surface`, `--wm-surface-hover`, `--wm-error` cleanly for TUI/WM chrome, which should remain the freestanding CSS-to-token carrier alongside Studio semantic exports.

---

## 5. Browser Vulkan Provenance & Carbon Lib Packs (`release/1.0.0` Reconciliation)

- **Browser 4-tier provenance (`src/app/browser/render_lane.spl` lines 132–135 & `vulkan_direct_present_lane.spl`):**
  - `BROWSER_GPU_TIER_SOFTWARE = "software"`
  - `BROWSER_GPU_TIER_CPU_UPLOAD = "cpu_paint_vulkan_present"`
  - `BROWSER_GPU_TIER_GPU_READBACK = "gpu_paint_diag_readback"`
  - `BROWSER_GPU_TIER_GPU_DIRECT = "gpu_paint_direct_present"`
  - Wave 8 (`REQ-SBVP-025..028`) closed gaps `G1`–`G6` on Linux `aarch64` (`NVIDIA GB10`), including `BrowserChromeLayout` (`src/app/browser/interactive_shell.spl`) and `browser_detect_execution_mode`. Multi-OS runners (Windows `x86_64`, macOS `arm64` MoltenVK) and 400/1,600-slot sweeps remain external CI scope.
- **Carbon library packs (`config/build/carbon_lib_packs.sdn` & `scripts/build/build-carbon-libs.shs`):**
  - `simple_common` (`2.9.0`, `abi 2.9`, `src/lib/common`, deps `none`)
  - `simple_nogc_sync_mut` (`1.41.0`, `abi 1.41`, `src/lib/nogc_sync_mut`, deps `simple_common+simple_nogc_sync_immut+simple_nogc_async_mut`)
  - `simple_gc_async_mut` (`2.2.0`, `abi 2.2`, `src/lib/gc_async_mut`, deps `simple_common+simple_gc_async_immut`)
  - **Tree-size gate (`scripts/check/check-tree-size-push.shs`):** Enforces `CFG_TOL_PERMILLE = 15` (`+-0.15%`) and directory floors (`src/lib`, `src/app`, `src/compiler`, `src/os`, `src/runtime`), requiring external publisher repositories for large icon/media catalogs rather than committing thousands of binary files into `ormastes/simple`.
