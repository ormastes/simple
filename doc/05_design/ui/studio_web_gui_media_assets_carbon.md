# Detail Design — Studio Web, GUI, Media & Assets (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138`  
**Covers:** `REQ-SWGM-001`..`REQ-SWGM-010`, `NFR-SWGM-001`..`NFR-SWGM-006`

---

## 1. Frame-Oriented Image Request, GIF & JXL Decoders (`common.image`)

### 1.1 Data Contracts
- `ImageDecodeRequest`:
  - `bytes: [u8]` (immutable compressed payload)
  - `declared_media_type: text` (`"image/gif"`, `"image/jxl"`, `"image/png"`, `"image/webp"`, `"image/svg+xml"`, etc.)
  - `max_pixels: i64`, `max_decoded_bytes: i64`
  - `frame_intent: ImageFrameIntent` (`PosterOnly`, `FrameIndex(i64)`, `AllFramesBounded(i64)`)
  - `output_format: ImagePixelFormat` (`StraightRgba8`, `PremulArgb8`, `HdrLinear16`)
  - `color_space: ImageColorTarget` (`Srgb`, `DisplayP3`, `LinearSrgb`)
  - `scope_id: text` (isolates web origin caches from `"studio-pack"` assets)
  - `theme_gen: i64`, `device_gen: i64`, `cancelled: bool`
- `ImageExecutionReceipt`:
  - `mode: text` (`"PureSimpleScalar"`, `"PureSimpleSimd"`, `"HybridGpu"`, `"FullGpuDecode"`)
  - `backend: text` (`"cpu"`, `"x86_avx2"`, `"arm_neon"`, `"vulkan_spirv"`, `"cuda_graphs"`, `"metal_msl"`)
  - `readback_bytes: i64` (`0` for GPU display lease)
  - `fallback_reason: text` (empty when primary route succeeded)
- `ImageDecodeResult`:
  - `info: ImageInfo`, `alpha_mode: text` (`"straight"` | `"premultiplied"`), `frames: [ImageFrameSlice]`, `lease: ImageSurfaceLease` (`CpuPixels([u32])` | `GpuTextureHandle(u64)`), `receipt: ImageExecutionReceipt`.
- `decode_image_to_argb_bounded(format, bytes, max_pixels)` remains the synchronous wrapper calling `ImageDecodeRequest` with `PosterOnly` + `PremulArgb8`.

### 1.2 GIF87a/89a Decoder (`src/lib/common/image/gif_decode.spl`)
1. Validate 6-byte magic (`GIF87a` or `GIF89a`), read `logical_w`, `logical_h`, packed GCT flags, `bg_index`.
2. Enforce `logical_w > 0`, `logical_h > 0`, `logical_w * logical_h <= max_pixels` **before** allocating canvas/previous-frame buffers.
3. Iterate blocks (`0x21` GCE/Netscape/Comment extensions, `0x2C` Image Descriptor, `0x3B` Trailer):
   - Parse GCE: `disposal` (`0..3`), `transparent_flag`, `transparent_index`, `delay_cs` (`* 10` ms; presentation layer may apply minimum visible floor separately from decoded metadata).
   - Parse local color table if present; otherwise borrow GCT.
   - Run bounded LZW (`min_code_size` in `2..8`, max `4096` dict entries, clear code resets, EOI stops, out-of-range code returns `Err("gif-invalid-lzw-code")`).
   - De-interlace 4-pass rows if interlace bit `0x40` set; composite onto canvas honoring transparent index and disposal (`2` restore-bg, `3` restore-previous).

### 1.3 Pure-Simple JPEG XL Decoder (`src/lib/common/image/jxl_*.spl`)
1. Reuse `jpeg_xl_image_info` box walker (`ftyp`, `jxlc`, `jxlp`) and size header parser from `image_info.spl`; enforce `width * height <= max_pixels` prior to allocation.
2. **Phase-1 Modular RGBA Slice:** Decode `SizeHeader`, `ImageMetadata` (bit depth `8`, alpha extra channel, default sRGB or flagged ICC), `FrameHeader` (Modular flag, group size, TOC), prefix/Brunsli rANS entropy + hybrid integer coding, MA tree predictors, RCT / Palette / Squeeze transforms, outputting exact straight/premultiplied RGBA8.
3. **Phase-2/3 Expansion:** VarDCT LF/HF passes, Gaborish + EPF, splines/patches/noise, animation frames, XYB/ICC device transforms, and lowered compute shaders for `vulkan_spirv`, `cuda_graphs` (+ Vulkan external-memory `VkDeviceMemory` import), and `metal_msl` sharing identical arithmetic rounding rules.

### 1.4 Bounded Cache Key & Lease Ownership
- Cache key tuple: `(scope_id, sha256_digest, format, target_w, target_h, orientation, frame_index, alpha_mode, color_space, theme_gen, device_gen)`.
- Stored in `BoundedByteLruCache` with hard byte ceiling; cancelled requests or invalidated `theme_gen`/`device_gen` evict stale leases immediately after fence completion.

---

## 2. Carbon 60-App / 216-Action Registry & 66 Rights-Holds (`app_icon_registry.spl`)

1. **60 Apps & 2-Circle Ice Man Brand Marks:**
   - Retains all 46 existing apps in `app_icon_all_specs()` (`browser`..`solitaire`) and adds 14 Carbon Studio & Ice Man entries (total **60**), including the 2-Circle Ice Man suite (`iceman`, `iceman_spark`, `iceman_crest`, `iceman_link`, `loader` with `tui_badge` **`oo`**, **`*o`**, **`^o`**, **`8_`**, **`Lo`** respectively).
   - **Collision fix:** `llm_dashboard` keeps `tui_badge: "Ld"`; `loader` explicitly uses `"Lo"` so all 60 `tui_badge` strings are pairwise distinct (`2` printable ASCII chars each).
2. **216 Action/Category IDs & 26 Batch-3 Aliases:**
   - Expand `app_icon_action_specs()` from 31 to 216 canonical IDs grouped by `nav`, `tab`, `security`, `file`, `edit`, `view`, `media`, `git`, `debug`, `ai`, `pkg`, and `window` categories.
   - Expand `app_icon_canonical_id()` with 26 Batch-3 aliases (on top of the 8 existing app alias groups) so legacy, CLI, and designer IDs resolve deterministically to canonical IDs.
3. **66 Fail-Closed Trademark Rights-Holds (`app_icon_rights_hold_reason(raw_id)`):**
   - Pure lookup table of 66 held third-party OS/vendor/app trademarks and proprietary symbol namespaces (e.g., `finder`, `safari`, `app_store`, `siri`, `sf_symbols`, `macos`, `tahoe`, `sequoia`, `sonoma`, `apple_*`, `traffic_light*`, `genie_warp`, `iphone`, `ipad`, `chrome_*`, `edge_*`, `windows_*`, `office_365*`, `copilot*`, etc.).
   - Any non-aliased external trademark lookup or asset registration matching the 66-entry rights-hold table fails closed (`Err("trademark-rights-hold:<id>")`), while safe Studio replacements (`"finder" -> "files"` File Vault, `"safari" -> "browser"` Orbital Globe) resolve only to clean-room Studio recipes.

---

## 3. Offline SPM Asset Pack Manifest & Descriptor (`app.pkg` / `common.ui`)

- **Archive Format (Fixing v1 ZIP Defect):** Asset packs (`@ormastes/studio-icons`, `@ormastes/ui-assets`) are packed as `simple-spk-archive/1` (`container: "tar"`, `compression: "gzip"`) validated by `validate_package_archive_descriptor` in `src/app/pkg/archive_descriptor.spl`.
- **Payload Entry `assets/icon_pack_manifest.sdn`:**
  - Lists `(icon_id, variant_role, format, intrinsic_px, density, path, sha256, playback_policy, license, author)` with bounded manifest size (`<= 256 KiB`), validated before activation.
  - Asset variants (`svg`, `jxl`, `gif`, `png`) remain read-only data; `PackageDescriptorVariant` has `compiler_abi: None`, `runtime_abi: None`, `plugin_abi: None`, `phase: None`.
  - Missing/disabled optional pack transparently falls back to built-in procedural recipes in `studio_icon_renderer.spl`.

---

## 4. Web `<picture>`, Studio CSS & `BrowserSession` Integration

- **`theme_showcase.html` & `simple_default.css` (Fixing v1 HTML/CSS Defects):**
  - Replace the third-party quote (`— Steve Jobs`) with original Simple project copy.
  - Replace the single `<img>` placeholder with progressive `<picture>`:
    ```html
    <picture>
      <source type="image/jxl" srcset="data:image/jxl;base64,...">
      <source type="image/svg+xml" srcset="data:image/svg+xml,...">
      <img src="data:image/png;base64,..." width="200" height="150" decoding="async" alt="Studio Sample">
    </picture>
    ```
  - Replace `-apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue"` in `simple_default.css` with bundled SIL OFL tokens (`"Inter", "Plus Jakarta Sans", "Noto Sans", sans-serif` and `"JetBrains Mono", "Noto Sans Mono", monospace`), add `--app-content-well` (`0px` backdrop blur, opaque), and honor `@media (prefers-reduced-motion: reduce)`.
- **`BrowserSession` (`src/lib/gc_async_mut/web/browser_session_loading.spl`):**
  - `_store_image_response` accepts `image/gif` and `image/jxl` through `image_decoder_format` and `decode_image_to_argb_bounded`, preserving header-first `BROWSER_MAX_IMAGE_PIXELS` checks and negative signature errors (`"image load error: invalid GIF signature"`, `"image load error: invalid JPEG XL signature"`).
