# Web Variety Rendering Quality & Chrome 159 Parity System Specification

- **System Spec:** [web_variety_rendering_quality_spec.spl](file:///C:/dev/simple/test/03_system/ui/web_variety_rendering_quality_spec.spl)
- **Implementation:** [variety_web_quality_suite.spl](file:///C:/dev/simple/src/lib/gc_async_mut/gpu/browser_engine/variety_web_quality_suite.spl)
- **Telemetry & SDN Evidence:** [carbon_gui_web_vulkan_simd_wm_qemu_report_2026-12-16.md](file:///C:/dev/simple/doc/08_tracking/perf/carbon_gui_web_vulkan_simd_wm_qemu_report_2026-12-16.md)
- **Status:** Active — 4/4 scenarios passed (`outcome=OK`)

## Scenario Manual

### 1. 10-Website Variety Corpus Parity vs Google Chrome 159
Renders 10 distinct web layouts at `1280x800` across Pure-Simple `cpu_scalar`, `cpu_simd` (`AVX2`), honest GPU capability probes (`directx` / `vulkan`), and headless Google Chrome (`159.0.8154.60`).

![10-Site Pure-Simple vs Chrome 159 Comparison Grid](../../image/03_system/ui/carbon_gui_quality_20261216/web_variety_compare_grid.png)

- `03_analytics_dashboard`: **28.07 dB PSNR**, **97.93% tol-8**, **100.00% scalar==SIMD**
- `07_liquid_dark_devhub`: **28.16 dB PSNR**, **97.58% tol-8**, **100.00% scalar==SIMD**
- `02_docs_code_portal`: **21.38 dB PSNR** (up from `14.38 dB` after `<pre>` flex min-content fix), **95.25% tol-8**
- `06_studio_media_showcase`: **18.73 dB PSNR** (up from `13.30 dB` after `@media(`/`simple_default.css` `:root` variable scoping fix), **92.09% tol-8**

### 2. Fail-Closed Backend Provenance Contract
- `DirectX` / `Vulkan` probes on Windows (`GT 705`) hosts without hardware ICDs report `ENVIRONMENT_BLOCKED_NO_D3D11_DEVICE` / `ENVIRONMENT_BLOCKED_NO_HOST_VK_ICD` (`VK_ERROR_INITIALIZATION_FAILED (-3)`) and never relabel CPU fallback frames as hardware GPU frames.

### 3. Linux/WSL2 Mesa Lavapipe Vulkan 1.3 Live Device Readback (`1280x800`)
Exercised via `scripts/check/carbon_vulkan_lavapipe_suite.spl` (`llvmpipe (LLVM 20.1.2, 256 bits)`, `vulkan_device_kind: "lavapipe_software_vulkan_icd"`, `hardware_vulkan_claimed: false`, `readback_source: "device_readback"`):

![Web Variety Mesa Lavapipe Readback Strip](../../image/03_system/ui/carbon_gui_quality_20261216/web_vulkan_lavapipe_readback.png)

- **10/10 corpus sites** executed through `VulkanBackend` with `readback_source == "device_readback"`, `device_identity=1`, and `0` fallback refusals (`ormastes/simple-browser#8` @ `b50a8b395e32`).
- **9/10 sites** achieved **100.00% bit-exact parity** (`0` diff pixels, `99.99 dB PSNR` vs `cpu_simd`, warm latency `446.82–6752.35 ms`).
- `06_studio_media_showcase` executed Vulkan glass materials (`vulkan-device-glass-v1`) with `device_readback` at **95.05% exact / 96.26% tol-8 / 23.25 dB PSNR** (`warm=1136.16 ms`).
