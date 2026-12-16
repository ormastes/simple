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
- Honesty & Board-Runnable Law: `VulkanCompositorBackend.is_available() == false` in-guest (`3` ops rejected cleanly); Windows offline qualification records `qemu_live_boot = ENVIRONMENT_BLOCKED_NO_PREBUILT_ESP` (`-kernel` and `isa-debug-exit` forbidden).

### 3. Live Board-Runnable OVMF UEFI QEMU Boot & QMP `screendump` (`1280x800x32`)
- **Merged in `ormastes/simple-os#8` (`2ecd283eee96`):** Freestanding Pure-Simple Studio WM (`compositor/ovmf_gop_wm_guest.spl`, `--target x86_64-unknown-none`) booted via `OVMF_CODE_4M.fd` (`if=pflash`) + FAT32 ESP `EFI/BOOT/BOOTX64.EFI` on Bochs BGA (`LFB=0x80000000`) with zero `-kernel` or `isa-debug-exit`:
  - `liquid_dark`: `C0=607.59M` cycles (`1.00x`), `C1_MMX_SWAR=366.05M` (**1.66x**), `C2_RETAINED=127.21M` (**4.78x**), `HASH=0x3f6b6f20`, `PARITY_OK=1`.
  - `aqua_light`: `C0=623.66M` cycles (`1.00x`), `C1_MMX_SWAR=379.55M` (**1.64x**), `C2_RETAINED=125.69M` (**4.96x**), `HASH=0xdd28a494`, `PARITY_OK=1`.

![SimpleOS Live OVMF UEFI Boot Liquid Dark](../../image/03_system/ui/carbon_gui_quality_20261216/simpleos_qemu_ovmf_live_boot_liquid_dark.png)
![SimpleOS Live OVMF UEFI Boot Aqua Light](../../image/03_system/ui/carbon_gui_quality_20261216/simpleos_qemu_ovmf_live_boot_aqua_light.png)
