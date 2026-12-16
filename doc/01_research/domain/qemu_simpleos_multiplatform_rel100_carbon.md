# Domain Research — Firmware Boot, Cross-Architecture QEMU & Honest Multi-Platform Qualification

**Date:** 2026-12-15 (KST)

## 1. Real-Firmware Boot vs Direct-Kernel Shortcuts

- **EDK II OVMF / AAVMF:** Firmware boots require immutable `CODE` (`readonly=on`) and per-run disposable writable `VARS` pflash images, booting standard PE/COFF EFI binaries (`BOOTX64.EFI`, `BOOTIA32.EFI`, `BOOTAA64.EFI`) from FAT ESP media rather than QEMU `-kernel` ELF shortcuts or x86 `isa-debug-exit` hacks.
- **RISC-V OpenSBI & M-Mode Baremetal:** M-mode firmware images (`fw_rv32`, `fw_rv64`) run directly with `-machine virt -bios none -kernel <elf>` under QEMU virt, while S-mode OS guests boot beneath OpenSBI (`fw_jump.bin` / `fw_dynamic.bin`) and optional U-Boot stages.
- **ARM64 Exception Level Unwinding:** Concurrent user processes on AArch64 require per-task (PID-keyed) recorded handoff tables and stack-chained EL1 callee-saved + translation-regime (`ttbr0_el1`/`sctlr_el1`/`tcr_el1`/`mair_el1`) frames so synchronous SVC exit restores the invoking kernel call frame rather than overwriting single-slot globals or halting QEMU.

## 2. Cross-Architecture Emulation vs Native Qualification Boundaries

- **TCG vs KVM Separation:** Cross-architecture QEMU emulation (`x86_64`, `i386`, `riscv64`, `riscv32`, `arm` on an `aarch64` host) proves ABI correctness, linker/image layout, exception handling, and functional serial/virtio contracts, but cannot stand in for native performance baselines, host driver behaviors (Metal/CUDA/FreeBSD jails), or physical board flash/JTAG runs.
- **Evidence Integrity:** Tracking v2 requires separating `component_id` ownership, environment `scope_selectors`, `verification` execution vs unimplemented `implementation` prerequisites, and per-host `acceptance_receipts` bound to `source_sha`, `artifact_digest`, `stage`, and `environment_id`.
