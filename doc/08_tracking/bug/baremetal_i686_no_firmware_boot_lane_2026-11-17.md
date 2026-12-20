# Baremetal i686: no real-firmware boot lane (2026-11-17)

- id: `baremetal_i686_no_firmware_boot_lane_2026_11_17`
- severity: P3
- status: duplicate of `baremetal_i686_no_real_firmware_boot_lane_2026-11-16` (QEMU lane landed; residual tracked there)

## What works
`native-build examples/09_embedded/freestanding_hello/main.spl --target i686-unknown-none --emit-object`
exits 0 (1536-byte object, phase-2 compiler, WSL Ubuntu-24.04).

## Blocker (precise)
1. No 32-bit x86 UEFI firmware is installed: `/usr/share/OVMF` has only the X64
   `OVMF_CODE_4M*.fd`. The `ovmf-ia32` package (candidate 2024.02-2ubuntu0.10)
   is not installed. The shared box has no passwordless root.
2. The check has no `i686` case. That case needs `crt0_i686.S` (cdecl: args on the
   stack, so `bm_putc`/`bm_store8` read `4(%esp)`/`8(%esp)`), a
   `i686-unknown-windows` PE stub with `/machine:x86` and `BOOTIA32.EFI`, and a
   `cdecl` call into the image.

## Next step
Install `ovmf-ia32`, or extract its .deb without root as was done for LLVM 23.
Then add the crt0 and the check case, booting with `qemu-system-i386 -machine q35`
and OVMF IA32 pflash. Never `-kernel`.

## Triage 2026-12-06 (lane p3d) — duplicate; QEMU half resolved

Same gap as `baremetal_i686_no_real_firmware_boot_lane_2026-11-16.md` (no IA32
OVMF, no `i686` case in `check-baremetal-efi-boot.shs`). That case now exists on
`origin/release/1.0.0` (`fe9d5e01b9c`): `check-baremetal-efi-boot.shs` lines
12, 154-157, 222, 307 (OVMF32 pflash -> FAT ESP `BOOTIA32.EFI`,
`qemu-system-i386`, `crt0_i686`, `bm_rt32.spl`). `f03ec605805` (PR #10237)
boots this record's `freestanding_hello` on OVMF IA32 with the exact
transcript; the Simple-linker lane is evidenced in
`simple_linker_no_i386_baremetal_2026-11-18.md`. The remaining work (the
`fw_xc` image via `BM_SRC`, and a board run) is tracked only in the 2026-11-16
record.
