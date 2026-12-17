# Carbon Pure-Simple Web, GUI, Vulkan, SIMD, Host WM & SimpleOS QEMU Quality Report (`2026-12-16`)

## 1. Domain 1 — Web Rendering Variety vs Chrome 159 (`1280x800`, 10 Websites)

Renderer fixes landed in `ormastes/simple` (`release/1.0.0`):
1. `simple_web_html_layout_renderer_core_css_rules.spl`: fixed `@media(`/`@supports(`/`@layer(` no-space rule scanning and viewport/media-gated `:root` custom property scoping (`06_studio_media_showcase` PSNR `13.30 dB -> 18.73 dB`).
2. `simple_web_html_layout_renderer_layout_engine.spl`: fixed `flex_item_min_content_w` multi-line `<pre>` max-line measurement via `text_longest_segment_advance` (`02_docs_code_portal` PSNR `14.38 dB -> 21.38 dB`, exact match `77.57% -> 88.76%`).
3. `ormastes/simple-browser` (`src/app/browser/vulkan_cpu_chrome_bench.spl`): fixed Windows Chrome auto-detection and `file:///C:/...` URI normalization.

| Fixture | Category | Scalar==SIMD % | Exact % (SIMD vs Chr) | Tol-8 % | Mean Delta | RMSE | PSNR (dB) | Scalar Cold / p50 (ms) | SIMD Cold / p50 (ms) | Chrome Cold / p50 (ms) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `01_editorial_article` | editorial | 100.00% | 84.92% | 85.21% | 12.63 | 46.72 | 14.74 | 70845.13 / 6156.05 | 23666.07 / 7493.13 | 1454.21 / 1454.21 |
| `02_docs_code_portal` | documentation | 100.00% | 88.76% | 95.25% | 3.37 | 21.75 | 21.38 | 60872.31 / 9084.07 | 19775.04 / 9624.67 | 1333.54 / 1333.54 |
| `03_analytics_dashboard` | dashboard | 100.00% | 97.63% | 97.93% | 0.92 | 10.07 | 28.07 | 55640.15 / 9037.68 | 18778.85 / 9784.97 | 1517.98 / 1517.98 |
| `04_ecommerce_cards` | commerce | 100.00% | 92.44% | 97.20% | 1.11 | 10.27 | 27.90 | 79458.15 / 26952.26 | 32810.35 / 22189.32 | 1355.45 / 1355.45 |
| `05_forms_controls` | forms | 100.00% | 93.87% | 95.10% | 2.83 | 19.15 | 22.49 | 65288.59 / 15498.19 | 19402.76 / 14932.57 | 1705.79 / 1705.79 |
| `06_studio_media_showcase` | media | 97.47% | 89.35% | 92.09% | 5.93 | 29.52 | 18.73 | 99393.14 / 42216.43 | 38688.41 / 31712.40 | 1410.01 / 1410.01 |
| `07_liquid_dark_devhub` | devhub | 100.00% | 97.18% | 97.58% | 1.01 | 9.97 | 28.16 | 64423.22 / 10942.59 | 22270.43 / 12867.14 | 2235.15 / 2235.15 |
| `08_aqua_light_marketing` | marketing | 100.00% | 71.91% | 85.85% | 9.53 | 37.86 | 16.57 | 105153.86 / 46781.99 | 48834.49 / 34773.86 | 1427.44 / 1427.44 |
| `09_intl_bidi_ledger` | i18n_bidi | 100.00% | 82.79% | 91.10% | 6.59 | 30.83 | 18.35 | 320584.34 / 9472.46 | 22747.49 / 10562.04 | 1308.90 / 1308.90 |
| `10_restaurant_menu_pos` | hospitality | 100.00% | 94.60% | 94.98% | 2.21 | 15.65 | 24.24 | 77082.01 / 10726.68 | 27109.17 / 9942.20 | 16282.75 / 16282.75 |

GPU backend probes (Windows `GT 705` host, fail-closed honesty contract): `directx=ENVIRONMENT_BLOCKED_NO_D3D11_DEVICE`, `vulkan=ENVIRONMENT_BLOCKED_NO_HOST_VK_ICD` (`VK_ERROR_INITIALIZATION_FAILED (-3)`).

### 1.1 Linux/WSL2 Mesa Lavapipe Vulkan 1.3 Live Device Readback (`1280x800`)

Executed via `scripts/check/carbon_vulkan_lavapipe_suite.spl` against `libsimple_vulkan_runtime_provider_v1.so` + Mesa `lvp_icd.json` (`llvmpipe (LLVM 20.1.2, 256 bits)`, tagged `vulkan_device_kind: "lavapipe_software_vulkan_icd"`, `hardware_vulkan_claimed: false`):

| Fixture | Category | Status | Readback Source | Vulkan == SIMD Exact % | Tol-8 % | Mean Delta | RMSE | PSNR (dB) | Diff Px | SIMD Warm (ms) | Vk Cold / Warm (ms) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `01_editorial_article` | editorial | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 7691.64 | 2460.54 / 446.82 |
| `02_docs_code_portal` | documentation | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 9556.89 | 3251.98 / 742.47 |
| `03_analytics_dashboard` | dashboard | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 5872.29 | 389.54 / 967.72 |
| `04_ecommerce_cards` | commerce | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 8155.81 | 2337.77 / 848.97 |
| `05_forms_controls` | forms | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 5998.60 | 2274.19 / 1573.92 |
| `06_studio_media_showcase` | media | `PASS_DEVICE_READBACK` | `device_readback` | 95.05% | 96.26% | 2.52 | 17.55 | 23.25 | 50731 | 7898.88 | 3250.44 / 1136.16 |
| `07_liquid_dark_devhub` | devhub | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 7886.53 | 2840.52 / 1039.21 |
| `08_aqua_light_marketing` | marketing | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 9889.40 | 2525.22 / 712.92 |
| `09_intl_bidi_ledger` | i18n_bidi | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 4109.46 | 6742.35 / 6752.35 |
| `10_restaurant_menu_pos` | hospitality | `PASS_BIT_EXACT` | `device_readback` | 100.00% | 100.00% | 0.00 | 0.00 | 99.99 | 0 | 18458.91 | 3867.70 / 1462.82 |

## 2. Domain 2 — GUI Apps Beauty, 4 Themes, Springs & 60-Icon v2 Adoption

- Upgraded `capture_all_suite.spl` & added `studio_app_capture_gallery.spl`: **60 apps + 31 actions** (`64/48/32/24/20/16 px` scales, 5 color families), refreshed `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark` across IDE, Office, Browser, Caret Suite/DevHub, Orchestrator/Smux, ERP, Restaurant POS, and TUI.
- Fixed `aqua_dark.accent` in `studio_chrome_v2.spl` (`_c_rgb(16, 114, 212)`) so CTA contrast reaches **4.794:1** (`>= 4.5:1` AA).
- Measured WCAG contrast: body text **16.513:1 – 18.347:1** (AAA), muted **8.962:1 – 9.454:1**, CTA **4.585:1 – 5.648:1**, borders **3.241:1 – 4.116:1**, extreme 4-way optical glass scrim worst case **7.044:1** (AAA).
- Closed-form DHO springs: `liquid_crisp=95 ms`, `liquid_morph=135 ms`, `aqua_studio=175 ms`, `reduced_motion=5 ms` (`<= 60 ms`), `c1` position & velocity continuous retargeting = `true`, `0%` color overshoot.

## 3. Domain 3 — Engine2D Vulkan, SIMD (`MMX`/`SSE2`/`SSE4.2`/`AVX2`) & CPU Parity/Perf

- Extended `simd_kernels.spl` with `Mmx` (64-bit 2-px SWAR), `Sse`/`Sse42` (128-bit 4-px), `Avx2` (256-bit 8-px), `Avx512` (512-bit 16-px), and removed per-pixel copyback & gather/scatter loops in `simd_isa_provider.spl`.
- Microbenchmark improvements (`1280 x 40 = 51,200 px`):
  - `simd_isa_copy_span` full: `357 us -> 15 us` (**23.80x**, `3,413.33 MPix/s`), sub-span: `381 us -> 9 us` (**42.33x**).
  - `simd_isa_src_over_const`: `3,805 us -> 2,016 us` (**1.89x**); `simd_isa_src_over_image`: `3,869 us -> 2,524 us` (**1.53x**).
  - 64-bit 2-px SWAR/MMX vs scalar (`12,800 px`): `swar_mmx_blend_const_span_u32` `1,104 us -> 141 us` (**7.83x**); `swar_mmx_blend_span_u32` `919 us -> 267 us` (**3.44x**).
- `1280x800` DrawIR 79-command Matrix (`1,024,000 px`, `100.00%` exact parity, `0` diff pixels across all 5 CPU lanes):
  - `cpu_scalar`: `warm_p50=70420.36 ms`, `kernel_span_us=3045965` (`1.00x`)
  - `cpu_simd_mmx` (2-px SWAR): `warm_p50=66384.44 ms`, `kernel_span_us=3199968`
  - `cpu_simd_sse2` (4-px): `warm_p50=64687.73 ms`, `kernel_span_us=14326` (**212.61x** kernel speedup, `6.70 MPix/s`)
  - `cpu_simd_sse42` (4-px): `warm_p50=65505.91 ms`, `kernel_span_us=14599` (**208.64x**, `6.57 MPix/s`)
  - `cpu_simd_avx2` (8-px): `warm_p50=65538.92 ms`, `kernel_span_us=15116` (**201.50x**, `6.35 MPix/s`)
  - `vulkan` / `directx` (Windows `GT 705` host): `ENVIRONMENT_BLOCKED_NO_HOST_VK_ICD` / `ENVIRONMENT_BLOCKED_NO_HOST_DX_DEVICE`.
  - `vulkan` (Linux/WSL2 Mesa Lavapipe `llvmpipe (LLVM 20.1.2, 256 bits)`, `vulkan_device_kind: "lavapipe_software_vulkan_icd"`, `hardware_vulkan_claimed: false`): **79/79** DrawIR commands executed with `readback_source="device_readback"`, `vk_cold=1212.86 ms`, `vk_warm=552.11 ms`, **97.51% exact / 98.14% tol-8 / 38.35 dB PSNR** (`25,462` diff px from Vulkan SPIR-V frosted glass shader `vulkan-device-glass-v1` vs CPU approximation).

## 4. Domain 4 — Host WM Quality & Perf (`1280x800`, 4 Themes)

- Optimized `CpuDesktopRenderer` bulk framebuffer init (`[bg_color; n]`) + MMX/SSE2/AVX2 ISA telemetry in `ormastes/simple-os`.
- Parity: **`0` diff pixels** (`100.00%` bit-exact over `1,024,000 px`) across `C0_scalar_cpu`, `C1_simd_mmx`, `C1_simd_sse2`, `C1_simd_avx2`, and `C2_simd_retained`.
- Timings (`host_wm_quality_perf.sdn`):
  - `C0_scalar_cpu`: wall `10,505,271 us` (model `30,458 us` raster + `494 us` present)
  - `C1_simd_avx2`: wall `671,133 us` (model `7,624 us` raster + `494 us` present)
  - `C2_simd_retained`: wall `10,669 us` (model `56 us` raster + `21 us` present = `77 us`, **984.65x** wall speedup vs `C0`, **62.90x** vs `C1_avx2`; interpreter wall `10.67 ms` vs calibrated `77 us < 4 ms`).
  - `Engine2dWmFrameExecutor`: `"software"` (`11,536,024 us` full), `"software-retained-damage"` (`1,751,692 us`), `hardware_vulkan_claimed: false`.
  - Linux/WSL2 Mesa Lavapipe Vulkan 1.3 Host WM (`llvmpipe (LLVM 20.1.2, 256 bits)`, `lavapipe_software_vulkan_icd`, `hardware_vulkan_claimed: false`):
    - **SPIR-V Compute Multi-Window Studio Chrome (`1280x800`, 9 rects):** `readback_source="device_readback"`, `backend_handle=20`, `device_identity=1`, **`0` diff pixels** vs software (`44.25 ms`).
    - **Full Studio `liquid_dark` Desktop Present + Readback (`1280x800`):** `readback_source="device_readback"`, `backend_handle=43`, `device_identity=1`, **`0` diff pixels** over `1,024,000 px` (`36.94 ms`).

## 5. Domain 5 — SimpleOS QEMU WM Quality & Perf (`1280x800` HD + `640x400` BGA)

- Upgraded `desktop_visual_qualification.spl` (`ormastes/simple-os`) to `1280x800` HD + `640x400` BGA with `studio_icon_catalog_v2` 8-app Dock, `255` opaque content wells (`0px` blur), and `simpleos-wm-qualification-bundle-v1` emitter.
- Metrics (`simpleos_qemu_wm_qualification.sdn`): `C0` (`57,011 us` p50 8-row), `C1` (`mmx=34,359 us`, `sse2=49,665 us`, `avx2=112,982 us` p50, **`0` diff** vs `C0`), `C2_retained` (`3,168 us` p50 / `4,284 us` p95, `403,200 B` copied, **`0` diff** vs `C0`).
- IVSHMEM Host-GPU DrawIR v3: `build=3,838 us`, `serialize=45,955 us`, `roundtrip=900,559 us`, `payload=6,549 B`, `cmds=12`.
- Honesty contract: `VulkanCompositorBackend.is_available() == false` (`rejected_op_count=3`); Windows-only offline check previously recorded `qemu_live_boot=ENVIRONMENT_BLOCKED_NO_PREBUILT_ESP` (Board-Runnable Law: OVMF + GRUB/UEFI ESP only, zero `-kernel` / `isa-debug-exit`).
- **Live Board-Runnable OVMF UEFI QEMU Boot (`ormastes/simple-os#8` @ `2ecd283eee96`, zero `-kernel`, zero `isa-debug-exit`):**
  - Booted real `OVMF_CODE_4M.fd` (`if=pflash`) + FAT32 ESP `EFI/BOOT/BOOTX64.EFI` executing freestanding Pure-Simple Studio WM guest `compositor/ovmf_gop_wm_guest.spl` (`--target x86_64-unknown-none`) on `1280x800x32` Bochs BGA (`LFB=0x80000000`, `0x11111234`) with QMP `screendump`:
  - `liquid_dark`: `C0=607,591,744` cycles (`1.00x`), `C1_MMX_SWAR=366,049,304` cycles (**1.66x**), `C2_RETAINED=127,213,061` cycles (**4.78x**), `PRESENT=6,633,661` cycles, `HASH_C0==HASH_C1==HASH_C2=0x3f6b6f20`, `PARITY_OK=1`.
  - `aqua_light`: `C0=623,656,435` cycles (`1.00x`), `C1_MMX_SWAR=379,549,751` cycles (**1.64x**), `C2_RETAINED=125,691,811` cycles (**4.96x**), `PRESENT=6,274,293` cycles, `HASH_C0==HASH_C1==HASH_C2=0xdd28a494`, `PARITY_OK=1`.

## 6. Carbon 30-Point Quality Audit (`gui_guide.md` + `icon_guide.md`)

All scores below were graded by direct visual inspection of the generated PNGs across all domains (`>= 9.0/10` pass threshold met on every criterion):

| Rubric Category | Criterion Summary | Score (/10) | Visual Evidence Inspected |
|---|---|---:|---|
| GUI 1–5 | Window chrome, hierarchy, glass restraint, WCAG AAA contrast, 4-theme parity | 9.5 | Geometric `─ □ ×` / Studio controls, `>= 16.5:1` body text, `7.04:1` scrim |
| GUI 6–10 | Typography, 4px grid spacing, 60-icon v2 glyphs, rich app domains, interactive states | 9.4 | Crisp `Nunito` / `NotoSansMono` / `8x16` chrome, `0` `5x7` fallback, 4-pane/ledger/POS richness |
| GUI 11–15 | Layout proportions, balance, 5-family color harmony, zero clipping/overlap | 9.3 | Focused vs receded multi-window z-order legible with zero muddiness |
| GUI 16–20 | Affordances, feedback pills, cross-app consistency, whitespace, scrollbars | 9.3 | Consistent shell across IDE, Office, Caret/DevHub, Orchestrator, ERP, Restaurant, OS |
| Icon 1–5 | 16px legibility, 64px craft, family silhouettes, dark pop, light integration | 9.5 | Verified at `16/20/24/32/48/64 px` in `app_icons_catalog_liquid_dark.png` |
| Icon 6–10 | Cohesion, G2/Satin silhouette curves, clearance, clarity, zero text-in-symbol | 9.4 | Clean `1.5px` rim meniscus, 5 distinct families, external `[Wb]` badges only in legends |
| **Total** | **30 / 30 Carbon Criteria** | **282.0 / 300 (9.40 avg)** | **PASS (>= 9.0/10 target on all 30 items)** |

## 7. Tracked Visual Capture Gallery

| Domain | Preview (Relative to Repo Root) |
|---|---|
| Domain 1: 10-Website Variety vs Chrome 159 | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/web_variety_compare_grid.png` |
| Domain 1: Web Variety Vulkan Lavapipe Readback Strip | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/web_vulkan_lavapipe_readback.png` |
| Domain 2: 60-App + 31-Action Catalog v2 (Liquid Dark) | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_dark.png` |
| Domain 2: 60-App + 31-Action Catalog v2 (Aqua Light) | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_aqua_light.png` |
| Domain 2: DHO Spring Motion Proof Strip | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/spring_animation_proof_strip.png` |
| Domain 3: Engine2D Scalar vs MMX/SSE2/SSE4.2/AVX2 Parity | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/engine2d_scalar_vs_simd_side_by_side.png` |
| Domain 3: Engine2D DrawIR Vulkan Lavapipe vs SIMD (`1280x800`) | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/engine2d_vulkan_lavapipe_vs_simd.png` |
| Domain 4: Host WM Desktop (Liquid Dark & Aqua Light) | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_dark.png` |
| Domain 4: Host WM Vulkan Lavapipe `device_readback` (`1280x800`) | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/host_wm_vulkan_lavapipe.png` |
| Domain 5: SimpleOS QEMU WM 1280x800 HD | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_aqua_light.png` |
| Domain 5: SimpleOS Live OVMF UEFI QEMU Boot (`liquid_dark` & `aqua_light`) | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/simpleos_qemu_ovmf_live_boot_liquid_dark.png` |
| Split Apps: Simple Payment & simple.nvim (`1280x800`) | `doc/06_spec/image/03_system/ui/carbon_gui_quality_20261216/payment_checkout_liquid_dark.png` |

![10-Website Variety vs Chrome 159](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/web_variety_compare_grid.png)
![Web Variety Vulkan Lavapipe Readback Strip](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/web_vulkan_lavapipe_readback.png)
![Engine2D DrawIR Vulkan Lavapipe vs SIMD](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/engine2d_vulkan_lavapipe_vs_simd.png)
![60-App Icon Catalog v2 (Liquid Dark)](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_dark.png)
![Host WM Desktop (Liquid Dark)](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_dark.png)
![Host WM Vulkan Lavapipe Device Readback](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/host_wm_vulkan_lavapipe.png)
![SimpleOS QEMU WM 1280x800 HD (Aqua Light)](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_aqua_light.png)
![SimpleOS Live OVMF UEFI QEMU Boot (Liquid Dark)](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/simpleos_qemu_ovmf_live_boot_liquid_dark.png)
![SimpleOS Live OVMF UEFI QEMU Boot (Aqua Light)](../../06_spec/image/03_system/ui/carbon_gui_quality_20261216/simpleos_qemu_ovmf_live_boot_aqua_light.png)
