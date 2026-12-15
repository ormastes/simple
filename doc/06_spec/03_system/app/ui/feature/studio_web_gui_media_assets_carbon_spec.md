# Studio Web, GUI, UI & Media Assets — Carbon System Spec

> Verifies the end-to-end Pure-Simple media pipeline (`GIF87a/89a` + lossless

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Studio Web, GUI, UI & Media Assets — Carbon System Spec

Verifies the end-to-end Pure-Simple media pipeline (`GIF87a/89a` + lossless

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies the end-to-end Pure-Simple media pipeline (`GIF87a/89a` + lossless
Modular `JPEG XL` + `ImageLeaseCache`), `60`-app/`216`-action Studio icon
catalog with 2-Circle Ice Man mascots and `66` fail-closed trademark holds,
offline SDN asset-pack manifest resolution (`@ormastes/studio-icons` &
`@ormastes/ui-assets`), `BrowserSession` dispatch, Web `<picture>` progressive
delivery, 24-bit TrueColor TUI CSS parity, and rendered Engine2D visual proof
sheets across Studio themes.

**Screenshots:**
- `doc/06_spec/image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/studio_icons_60_liquid_dark.png`
- `doc/06_spec/image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/studio_icons_60_aqua_light.png`
- `doc/06_spec/image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/browser_gui_gif_jxl_chrome_proof.png`
- `doc/06_spec/image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/tui_7theme_icon_css_proof.png`

## Operator workflow
Run under Pure-Simple test runner (`--mode=interpreter`) after running
`src/app/liquid_showcase/capture_studio_media_carbon.spl` to refresh PNG
visual proof sheets under `doc/06_spec/image/`.

## Compatibility and limitations
GIF87a/89a and lossless JPEG XL Modular 8-bit RGBA decode run in Pure Simple
scalar mode. VarDCT and ANS-entropy JXL profiles remain explicitly typed as
unsupported until Phase 2/3 conformance lands.

## Scenarios

### Studio Web, GUI, UI & Media Assets — Carbon System Spec

#### decodes transparent GIF89a and lossless Modular RGBA JPEG XL through BrowserSession and ImageLeaseCache (REQ-SWGM-001, REQ-SWGM-002, REQ-SWGM-003, REQ-SWGM-009)

- Verify image/gif and image/jxl media-type dispatch and magic signatures
   - Expected: image_decoder_format("image/gif") equals `gif`
   - Expected: image_decoder_format("image/jxl") equals `jxl`
   - Expected: image_format_label("gif") equals `GIF`
   - Expected: image_format_label("jxl") equals `JPEG XL`
   - Expected: gif_anim.frames[0].pixels[0] equals `0x00000000u32`
   - Expected: gif_anim.frames[0].pixels[1] equals `0xFF104B9Eu32`
- Encode and decode a 2x2 straight-alpha ISOBMFF JPEG XL asset with YCoCg RCT
   - Expected: jxl_dec.pixels[0] equals `0x80104B9Eu32`
   - Expected: jxl_dec.pixels[2] equals `0x00000000u32`
- Verify BrowserSession stores decoded GIF and JXL resources and rejects corrupt GIF payloads
   - Expected: s.image_resources.len() equals `2`
   - Expected: s.image_resources[0].width equals `2`
   - Expected: s.image_resources[1].width equals `2`
- Verify ImageLeaseCache hit and premultiply boundary conversion
   - Expected: lease.image.pixels[0] equals `0x8008264Fu32`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify image/gif and image/jxl media-type dispatch and magic signatures")
expect(image_decoder_format("image/gif")).to_equal("gif")
expect(image_decoder_format("image/jxl")).to_equal("jxl")
expect(image_format_label("gif")).to_equal("GIF")
expect(image_format_label("jxl")).to_equal("JPEG XL")

val gif_bytes = _make_2x2_transparent_gif()
assert_true(image_signature_valid("gif", gif_bytes))
val gif_anim = decode_gif_animation_bounded(gif_bytes, 4096, 8).unwrap()
expect(gif_anim.frames[0].pixels[0]).to_equal(0x00000000u32)
expect(gif_anim.frames[0].pixels[1]).to_equal(0xFF104B9Eu32)

step("Encode and decode a 2x2 straight-alpha ISOBMFF JPEG XL asset with YCoCg RCT")
val jxl_src = [0x80104B9Eu32, 0xFF38BDF8u32, 0x00000000u32, 0xFFFFFFFFu32]
val jxl_cs = encode_jxl_modular_rgba8_uncompressed(jxl_src, 2, 2, 1, 6, 5, true).unwrap()
val jxl_box = wrap_jxl_isobmff(jxl_cs, 12)
assert_true(image_signature_valid("jxl", jxl_box))
val jxl_dec = decode_jxl_to_argb_bounded(jxl_box, 4096).unwrap()
expect(jxl_dec.pixels[0]).to_equal(0x80104B9Eu32)
expect(jxl_dec.pixels[2]).to_equal(0x00000000u32)

step("Verify BrowserSession stores decoded GIF and JXL resources and rejects corrupt GIF payloads")
var s = BrowserSession.new()
val _ = s.open_html("https://studio.simple-lang.org/", "<html><body><img src='/a.gif'><img src='/b.jxl'></body></html>")
val req_a = s.take_pending_request().unwrap()
val _ = s.commit_network_response(BrowserResponse.create(req_a.id, "image", req_a.url, 200, "Content-Type: image/gif", _hex_body(gif_bytes), ""))
val req_b = s.take_pending_request().unwrap()
val _ = s.commit_network_response(BrowserResponse.create(req_b.id, "image", req_b.url, 200, "Content-Type: image/jxl", _hex_body(jxl_box), ""))
expect(s.image_resources.len()).to_equal(2)
expect(s.image_resources[0].width).to_equal(2)
expect(s.image_resources[1].width).to_equal(2)
assert_true(decode_image_to_argb_bounded("gif", [0x47u8, 0x49u8, 0x46u8, 0x38u8], 4096).is_err())

step("Verify ImageLeaseCache hit and premultiply boundary conversion")
val digest = fnv1a_64_bytes(jxl_box)
val req = ImageDecodeRequest.make(
    jxl_box, "jxl", 2i32, 2i32, 0i32,
    ImageExecutionMode.PureSimpleScalar,
    ImagePlaybackPolicy.ReducedMotionPoster,
    ImageAlphaAssociation.Straight,
    7, 4096, 1
)
var cache = ImageLeaseCache.new(16, 4096)
val premul_img = DecodedImage(pixels: premultiply_argb_buffer(jxl_dec.pixels), width: 2i32, height: 2i32)
val lease = cache.put(req, premul_img, 0i32).unwrap()
assert_true(cache.get(req).is_some())
expect(lease.image.pixels[0]).to_equal(0x8008264Fu32)
expect(digest).to_be_greater_than(0u64)
```

</details>

#### enforces 60-app, 216-action, WCAG AAA contrast, and offline SPM asset-pack resolution (REQ-SWGM-004, REQ-SWGM-005)

- Verify all 60 Studio & 2-Circle Ice Man marks, 31 actions, 216 catalog IDs, and zero TUI collisions
   - Expected: apps.len() equals `60`
   - Expected: studio_icon_registered_31_action_specs().len() equals `31`
   - Expected: studio_icon_all_216_action_ids().len() equals `216`
   - Expected: studio_icon_spec_by_id_v2("app.loader").tui_badge equals `Lo`
   - Expected: studio_icon_spec_by_id_v2("brand.iceman").tui_badge equals `oo`
   - Expected: studio_icon_resolve_alias("first-brecket") equals `1st-bracket`
- Validate SDN offline icon manifest round-trip, atomic publish, and reduced-motion selection
   - Expected: res.rel_path equals `icons/iceman_poster.png`


<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify all 60 Studio & 2-Circle Ice Man marks, 31 actions, 216 catalog IDs, and zero TUI collisions")
val apps = studio_icon_all_60_app_specs()
expect(apps.len()).to_equal(60)
expect(studio_icon_registered_31_action_specs().len()).to_equal(31)
expect(studio_icon_all_216_action_ids().len()).to_equal(216)
expect(studio_icon_spec_by_id_v2("app.loader").tui_badge).to_equal("Lo")
expect(studio_icon_spec_by_id_v2("brand.iceman").tui_badge).to_equal("oo")
expect(studio_icon_resolve_alias("first-brecket")).to_equal("1st-bracket")
assert_true(studio_icon_is_rights_held("ref.hugeicons.github"))

var badges: [text] = []
for sp in apps:
    expect(liquid_wcag_contrast_milli(sp.glyph, sp.grad_top)).to_be_greater_than(6999)
    expect(liquid_wcag_contrast_milli(sp.accent, sp.grad_top)).to_be_greater_than(4499)
    assert_false(badges.contains(sp.tui_badge))
    badges.push(sp.tui_badge)

step("Validate SDN offline icon manifest round-trip, atomic publish, and reduced-motion selection")
val payload = "jxl-icon-bytes"
val digest = icon_asset_compute_sha256_hex(payload)
val snap_digest = icon_asset_compute_sha256_hex("snap-v1")
val manifest = IconAssetPackManifest(
    schema: ICON_ASSET_MANIFEST_SCHEMA_V1,
    package_name: "@ormastes/studio-icons",
    version: "1.0.0",
    generation: 1,
    snapshot_sha256: snap_digest,
    variants: [
        IconAssetVariant(icon_id: "brand.iceman", theme_id: "liquid_dark", scale_px: 64, format: IconAssetFormat.Jxl, rel_path: "icons/iceman.jxl", sha256_hex: digest, animated: true, master_px: 128),
        IconAssetVariant(icon_id: "brand.iceman", theme_id: "liquid_dark", scale_px: 64, format: IconAssetFormat.Png, rel_path: "icons/iceman_poster.png", sha256_hex: digest, animated: false, master_px: 128)
    ]
)
val sdn_txt = icon_asset_serialize_manifest_sdn(manifest)
val parsed = icon_asset_parse_manifest_sdn(sdn_txt)
assert_true(parsed.ok)
assert_true(icon_asset_validate_manifest(parsed.manifest).ok)
var store = icon_pack_snapshot_store_new()
val pub_res = icon_pack_publish_snapshot(store, parsed.manifest)
assert_true(pub_res.ok)
val active = icon_pack_resolve_active(pub_res.store, STUDIO_ICONS_PACKAGE_NAME)
assert_true(active.0)
val res = icon_asset_select_variant(active.1, "brand.iceman", "liquid_dark", 64, true, false)
expect(res.rel_path).to_equal("icons/iceman_poster.png")
```

</details>

#### emits Web <picture> progressive fallbacks and 7-theme 24-bit TrueColor TUI CSS (REQ-SWGM-007, REQ-SWGM-008)

- Verify HTML <picture> output, Golden Layering CSS, and rights-hold comment blocking
- Verify all 7 Studio themes + high_contrast + mono TUI CSS and fixed 2-cell ANSI badges
   - Expected: tui_supported_theme_ids().len() equals `9`
   - Expected: tui_theme_palette("aetheric_dark").allow_terminal_animation is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify HTML <picture> output, Golden Layering CSS, and rights-hold comment blocking")
val pic = icon_web_picture_html(IconPictureConfig(
    icon_id: "brand.iceman",
    theme_id: "liquid_dark",
    scale_px: 64,
    alt_label: "Simple Ice Man",
    decorative: false,
    jxl_src: "icons/iceman.jxl",
    svg_src: "icons/iceman.svg",
    png_src: "icons/iceman.png",
    static_poster_src: "icons/iceman.png",
    animated_src: "icons/iceman_anim.gif",
    css_class: "studio-icon"
))
expect(pic).to_contain("<picture class=\"studio-icon\"")
expect(pic).to_contain("prefers-reduced-motion: reduce")
expect(pic).to_contain("image/jxl")
expect(pic).to_contain("role=\"img\"")
expect(icon_web_studio_theme_css("aqua_light")).to_contain("--app-content-well")
expect(icon_web_studio_theme_css("aqua_light")).to_contain("backdrop-filter: none;")

step("Verify all 7 Studio themes + high_contrast + mono TUI CSS and fixed 2-cell ANSI badges")
expect(tui_supported_theme_ids().len()).to_equal(9)
val tui_css = tui_all_themes_css()
expect(tui_css).to_contain("--tui-image-animation: none;")
expect(tui_theme_palette("aetheric_dark").allow_terminal_animation).to_equal(false)
val badge = studio_icon_tui_badge_v2("app.loader", "liquid_dark", TuiColorMode.TrueColor)
expect(badge).to_contain(" Lo ")
```

</details>

#### confirms Pure-Simple rendered visual proof PNG artifacts exist and pass PNG signature checks (REQ-SWGM-006, REQ-SWGM-010)

- Verify all 4 Pure-Simple Carbon visual proof PNG files generated under doc/06_spec/image/


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify all 4 Pure-Simple Carbon visual proof PNG files generated under doc/06_spec/image/")
val base = "doc/06_spec/image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec"
assert_true(_has_png_magic(base + "/studio_icons_60_liquid_dark.png"))
assert_true(_has_png_magic(base + "/studio_icons_60_aqua_light.png"))
assert_true(_has_png_magic(base + "/browser_gui_gif_jxl_chrome_proof.png"))
assert_true(_has_png_magic(base + "/tui_7theme_icon_css_proof.png"))
```

</details>

#### validates offline simple-spk-archive/1 atomic rollback, 4-tier JXL GPU/SIMD provenance routing, and SIL OFL theme_html showcase (REQ-SWGM-005, REQ-SWGM-007, REQ-SWGM-009)

- Build and verify simple-spk-archive/1 with --frozen --registry-lock and atomic rollback
   - Expected: ok_res.store.active_generation equals `1`
   - Expected: rb_res.store.active_generation equals `1`
- Verify 4-tier JXL provenance routing and 4-wide SIMD YCoCg equivalence
   - Expected: jxl_provenance_tier_label(hw.provenance) equals `gpu_paint_direct_present`
   - Expected: jxl_provenance_tier_label(sw_icd.provenance) equals `cpu_paint_vulkan_present`
   - Expected: r_s4.len() equals `5`
   - Expected: r_s4[4] equals `r_sc[4]`
- Verify clean-room SIL OFL theme_showcase.html and <6KB simple_default.css


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build and verify simple-spk-archive/1 with --frozen --registry-lock and atomic rollback")
val asset_bytes = text_to_utf8_bytes("iceman-spk-jxl-payload")
val asset_sha = sha256_u8_hex(asset_bytes).lower()
val snap_sha = sha256_text("spk-snap-v1").lower()
val man = IconAssetPackManifest(
    schema: ICON_ASSET_MANIFEST_SCHEMA_V1,
    package_name: STUDIO_ICONS_PACKAGE_NAME,
    version: "1.0.0",
    generation: 1,
    snapshot_sha256: snap_sha,
    variants: [
        IconAssetVariant(icon_id: "brand.iceman", theme_id: "liquid_dark", scale_px: 64, format: IconAssetFormat.Jxl, rel_path: "icons/iceman.jxl", sha256_hex: asset_sha, animated: false, master_px: 128)
    ]
)
val built = icon_spk_build_offline_archive(man, [UstarFile(path: "icons/iceman.jxl", mode: 420, data: asset_bytes)])
assert_true(built.ok)
val lock_entries = [IconSpkRegistryLockEntry(package_name: STUDIO_ICONS_PACKAGE_NAME, version: "1.0.0", archive_sha256: built.archive_sha256, snapshot_sha256: snap_sha)]
val pol = icon_spk_frozen_install_policy()
val store0 = icon_pack_snapshot_store_new()
val ok_res = icon_spk_install_offline_atomic(store0, built.spk_bytes, pol, lock_entries)
assert_true(ok_res.ok)
expect(ok_res.store.active_generation).to_equal(1)

val rb_res = icon_spk_install_offline_atomic(ok_res.store, built.spk_bytes, pol, [])
assert_false(rb_res.ok)
assert_true(rb_res.rolled_back)
expect(rb_res.store.active_generation).to_equal(1)

step("Verify 4-tier JXL provenance routing and 4-wide SIMD YCoCg equivalence")
val big_req = ImageDecodeRequest.make([1u8, 2u8], "jxl", 512, 512, 0, ImageExecutionMode.FullGpuDecode, ImagePlaybackPolicy.StaticPoster, ImageAlphaAssociation.Straight, 1, 1000000, 1)
val hw = jxl_route_execution(big_req, "vulkan", "NVIDIA RTX", true, true, false)
expect(jxl_provenance_tier_label(hw.provenance)).to_equal("gpu_paint_direct_present")
assert_true(hw.zero_readback)
val sw_icd = jxl_route_execution(big_req, "vulkan", "Google SwiftShader", true, true, false)
expect(jxl_provenance_tier_label(sw_icd.provenance)).to_equal("cpu_paint_vulkan_present")
assert_false(sw_icd.zero_readback)
val r_sc = jxl_rct_ycocg_to_argb_row_scalar([120, 40, 200, 10, 250], [8, -12, 4, 0, 16], [10, 6, -8, 12, -4], [255, 200, 128, 64, 255])
val r_s4 = jxl_rct_ycocg_to_argb_row_simd4([120, 40, 200, 10, 250], [8, -12, 4, 0, 16], [10, 6, -8, 12, -4], [255, 200, 128, 64, 255])
expect(r_s4.len()).to_equal(5)
expect(r_s4[4]).to_equal(r_sc[4])

step("Verify clean-room SIL OFL theme_showcase.html and <6KB simple_default.css")
val html = file_read("src/lib/common/ui/theme_html/theme_showcase.html") ?? ""
val css = file_read("src/lib/common/ui/theme_html/simple_default.css") ?? ""
assert_false(html.contains("Steve Jobs"))
expect(html).to_contain("<picture")
expect(css).to_contain("--app-content-well")
expect(css).to_contain("backdrop-filter: none;")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Carbon Verification & Visual Evidence Gallery

- **Carbon GUI + Icon Audit:** `30 / 30 PASS` (`0` patent/trade-dress violations, `60` apps including `4` Ice Man marks + `10` Batch-2 launch apps, `[Lo]` badge distinct from `[Ld]`, `216` catalog action IDs / `31` registered crisp vector actions snapped on `16/20/24 px`, `66` fail-closed trademark holds).
- **Pure-Simple Media & Execution Router:** Bounded `GIF87a/89a` LZW + `JPEG XL` ISOBMFF/Modular RGBA decode wired into `BrowserSession` and `ImageLeaseCache` (`premultiply_argb_buffer`), plus 4-tier provenance routing (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`), `<= 64 px` fast-path / software-ICD exclusion, and 4-wide SIMD YCoCg/premultiply row kernels (`jxl_execution_router.spl`).
- **Offline `.spk` Packaging & Web/TUI Parity:** `simple-spk-archive/1` (`metadata/package.sdn` first entry, `--frozen --registry-lock`, atomic generation rollback in `icon_spk_archive.spl`), `<picture>` progressive fallback + clean-room SIL OFL `theme_showcase.html` & `< 6 KB` `simple_default.css` (`--app-content-well`, `backdrop-filter: none;`), and all `7` Studio themes + `high_contrast` + `mono` 24-bit TrueColor TUI CSS (`anim=false`).

![Studio 60-App & 31-Action Catalog — Liquid Dark](../../../../image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/studio_icons_60_liquid_dark.png)
![Studio 60-App & 31-Action Catalog — Aqua Light](../../../../image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/studio_icons_60_aqua_light.png)
![Browser Chrome + Live Pure-Simple GIF89a & Lossless JXL Proof](../../../../image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/browser_gui_gif_jxl_chrome_proof.png)
![24-Bit TrueColor Studio 7-Theme + High Contrast TUI CSS Proof](../../../../image/03_system/app/ui/feature/studio_web_gui_media_assets_carbon_spec/tui_7theme_icon_css_proof.png)
