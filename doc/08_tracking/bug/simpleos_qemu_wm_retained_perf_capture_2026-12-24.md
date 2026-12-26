# No retained perf capture exists for the SimpleOS window manager under QEMU

- Status: VERIFICATION_PENDING (P2) — 2026-12-26 o6-qemu-ci-fw-fpga: thor QEMU 8.2.2 (`simpleos-tools`) has `ivshmem-plain`/`ramfb`/`virtio-*`; `--self-test` PASS; `simpleos_qemu_wm_quality_perf_spec.spl` 3/4 PASS (1 fail: hardcoded `C:/dev/wt/` path); awaits Stage-4 compiler + `simpleos_gpu_host` + prebuilt ARM64 desktop image
- Split from: `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06`

The retained perf receipt for the SimpleOS window manager needs a SimpleOS image and QEMU. It needs neither macOS nor Metal, so any host with a suitable QEMU can produce it.

## Check

`test/03_system/ui/simpleos_qemu_wm_quality_perf_spec.spl`

## Known limit

Homebrew QEMU 10.2.2 on macOS arm64 has no ivshmem device, so `scripts/check/check-simpleos-arm64-unified-live.shs` cannot run there.
