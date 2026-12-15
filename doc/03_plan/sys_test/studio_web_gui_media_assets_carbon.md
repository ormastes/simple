# System Test Plan — Studio Web, GUI, Media & Assets (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138`  
**SPipe Spec Target (Implementation Owner):** `test/03_system/app/browser/feature/studio_web_gui_media_assets_carbon_spec.spl` (DO NOT create under `doc/06_spec/`)  
**Matchers Allowed (Built-in Only):** `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`

---

## 1. Requirement-to-Test Traceability Matrix

| REQ / NFR | Scenario & Verification Method | Positive & Negative Assertions |
|---|---|---|
| `REQ-SWGM-001` / `NFR-SWGM-001` | GIF87a/89a LZW, transparent index, interlace, disposal (`2` / `3`), GCE delay, and `BrowserSession` `image/gif` dispatch. | Positive: valid transparent & multi-frame GIF fixtures match pixel oracle; `image_decoder_format("image/gif") == "gif"`. Negative: malformed LZW code, truncated descriptor, `width*height > max_pixels` fail closed before allocation. |
| `REQ-SWGM-002` / `NFR-SWGM-002` | Pure-Simple JPEG XL (`image/jxl`) Modular RGBA scalar reference, SIMD kernels, and Vulkan/CUDA/Metal compute receipts. | Positive: lossless RGBA Modular JXL matches reference PNG pixel-for-pixel; `ImageExecutionReceipt` records exact mode & `0` routine readback on GPU display path. Negative: truncated `jxlc`/`jxlp` box or over-budget size header rejected before pixel allocation. |
| `REQ-SWGM-003` / `NFR-SWGM-002` | Frame-oriented `ImageDecodeRequest` / `ImageDecodeResult` + `BoundedByteLruCache` lease isolation (`scope_id`, `theme_gen`, `device_gen`). | Positive: warm icon lookup `p95 <= 0.25 ms`; synchronous `decode_image_to_argb_bounded` routes through shared core. Negative: cancelled request releases texture/pixel lease cleanly. |
| `REQ-SWGM-004` / `NFR-SWGM-004` | 60-app registry + 2-Circle Ice Man marks (`oo`, `*o`, `^o`, `8_`, `Lo`) + 216 actions + 26 Batch-3 aliases. | Positive: `app_icon_all_specs().len() == 60`, `app_icon_action_specs().len() == 216`, `loader.tui_badge == "Lo"`, `llm_dashboard.tui_badge == "Ld"`, `0` collisions. Negative: unknown ID falls back deterministically without panic. |
| `REQ-SWGM-005` / `NFR-SWGM-005` | 66 fail-closed third-party trademark rights-holds + zero banned trade dress (`Finder` face, `Safari` compass, `App Store` A, `Siri` orb, SF Symbols). | Positive: `theme_scale_matrix` audit reports `banned_motif_count == 0` and `0` rights-hold violations. Negative: registering or requesting any held trademark ID fails closed. |
| `REQ-SWGM-006` / `NFR-SWGM-005` | Offline SPM asset-pack (`@ormastes/studio-icons`, `@ormastes/ui-assets`) via `simple-spk-archive/1` (`tar` + `gzip`) descriptor & atomic rollback. | Positive: offline `--frozen` install, idempotent cache hit, rollback to prior generation, and built-in procedural fallback when pack absent. Negative: `.zip` archive or tampered SHA-256 manifest rejected. |
| `REQ-SWGM-007` / `NFR-SWGM-003` / `NFR-SWGM-004` / `NFR-SWGM-006` | Engine2D multi-scale (`64/48/32/24/20/16 px`) rendering across `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`. | Positive: `max_plate_delta_pct <= 14`, `min_focal_contrast_milli >= 7000`, `min_accent_contrast_milli >= 4500`, `0` dark-mode `#FFFFFF` plates; Carbon `pro` scores `>= 9.0/10` on all 30 rubric items. |
| `REQ-SWGM-008` | Web `<picture>` (JXL -> SVG -> PNG) in `theme_showcase.html` & Studio OFL font stack + `--app-content-well` in `simple_default.css`. | Positive: `<picture>` resolves JXL when supported and falls back cleanly; zero `-apple-system`/`Steve Jobs` strings. |
| `REQ-SWGM-009` | 24-bit TUI CSS (`--wm-*`) & 2-char badge parity across `TrueColor`, `256`, `16`, and `mono` modes. | Positive: all 60 `tui_badge` values have display width `2`, unique printable ASCII, and ANSI RGB output matching theme delta. |
| `REQ-SWGM-010` / `NFR-SWGM-002` | `BrowserSession` GIF/JXL dispatch + `BrowserChromeLayout` + 4-tier GPU provenance (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`). | Positive: `BrowserSession` stores decoded GIF/JXL pixels; Tier-4 direct present reports `readback_bytes == 0`; `browser_detect_execution_mode` detects interpreter demotion. |

---

## 2. Harness & Gate Verification Commands

- `bin/simple check src/lib/common` / `src/lib/nogc_sync_mut` / `src/lib/gc_async_mut` / `src/app/browser`
- `sh scripts/build/build-carbon-libs.shs --check-versions`
- `sh scripts/check/check-tree-size-push.shs`
- `sh scripts/audit/direct-env-runtime-guard.shs --working`
- `bin/simple test test/01_unit/lib/common/image/browser_image_decode_dispatch_spec.spl`
- `bin/simple test test/03_system/app/browser/feature/studio_web_gui_media_assets_carbon_spec.spl`
