# Host WM Vulkan, SIMD (`MMX`/`SSE2`/`AVX2`) & Scalar CPU Quality System Specification

- **System Spec:** [host_wm_vulkan_simd_cpu_quality_spec.spl](file:///C:/dev/simple/test/03_system/ui/host_wm_vulkan_simd_cpu_quality_spec.spl)
- **Implementation:** [wm_backend_quality_bench.spl](file:///C:/dev/simple/src/app/wm_showcase/wm_backend_quality_bench.spl)
- **Status:** Active — 4/4 scenarios passed (`outcome=OK`)

## Scenario Manual

### 1. Multi-Window Host WM 4-Theme Fidelity (`1280x800`)
Renders a multi-window Studio desktop (`SimpleOS` 28px bar, focused Browser/IDE window, unfocused Terminal & Caret Suite windows, and a 12-icon 60-catalog v2 Dock spanning all 5 color families) across `liquid_dark`, `liquid_light`, `aqua_light`, and `aqua_dark`.

![Host WM Liquid Dark Desktop](../../image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_dark.png)

### 2. Bit-Exact `C0` / `C1` (`MMX`/`SSE2`/`AVX2`) / `C2` Parity & Speedup
- **`0` diff pixels** (`100.00%` bit-exact over `1,024,000 px`) across `C0_scalar_cpu`, `C1_simd_mmx`, `C1_simd_sse2`, `C1_simd_avx2`, and `C2_simd_retained`.
- `C2_simd_retained` dirty-clip speedup: **`984.65x`** wall speedup vs `C0` (`10,669 us` vs `10,505,271 us` interpreter; calibrated model `56 us` raster + `21 us` present = `77 us`), **`62.90x`** vs `C1_simd_avx2`.
- Honest `Engine2dWmFrameExecutor` provenance (`software` / `software-retained-damage`; `hardware_vulkan_claimed: false`).
