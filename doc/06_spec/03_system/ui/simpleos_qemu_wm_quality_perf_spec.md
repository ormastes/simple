# SimpleOS QEMU WM Rendering Quality & Perf (`1280x800` HD + `640x400` BGA) System Specification

- **System Spec:** [simpleos_qemu_wm_quality_perf_spec.spl](file:///C:/dev/simple/test/03_system/ui/simpleos_qemu_wm_quality_perf_spec.spl)
- **Canonical OS Implementation:** `ormastes/simple-os@main` (`compositor/desktop_visual_qualification.spl`)
- **Status:** Active — 4/4 scenarios passed (`outcome=OK`)

## Scenario Manual

### 1. SimpleOS Baremetal Desktop Quality (`1280x800` HD & `640x400` BGA)
Verifies Golden Layering (`alpha=255` opaque wells, `0px` content blur), geometric window controls, tabular telemetry cards, and `studio_icon_catalog_v2` Dock icons across all 4 Studio themes.

![SimpleOS QEMU WM Aqua Light 1280x800](../../image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_aqua_light.png)

### 2. BGA `C0`/`C1`/`C2`, IVSHMEM Host-GPU DrawIR & Honesty Contract
- `C1` (`MMX` / `SSE2` / `AVX2`) & `C2` (`420x240` dirty-clip `p50=3,168 us` / `p95=4,284 us`): **`0` diff pixels vs `C0` scalar oracle**.
- IVSHMEM Host-GPU DrawIR v3: `build=3,838 us`, `serialize=45,955 us`, `payload=6,549 B`, `12` commands.
- Honesty & Board-Runnable Law: `VulkanCompositorBackend.is_available() == false` in-guest (`3` ops rejected cleanly), `qemu_live_boot = ENVIRONMENT_BLOCKED_NO_PREBUILT_ESP` (OVMF + GRUB ESP required; `-kernel` and `isa-debug-exit` forbidden).
