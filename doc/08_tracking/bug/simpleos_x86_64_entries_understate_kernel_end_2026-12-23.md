# x86-64 example kernels give programs the kernel's own memory

Status: FIXED 2026-12-23 (source). Kind: security, kernel memory corruption.

A kernel tells the page allocator where its own image ends
(`pmm_init_identity_range(total, kernel_start, kernel_end)`). 14 entries in
`examples/09_embedded/simple_os/arch/x86_64/` passed a number that is too low.
The allocator then put its bitmap inside the kernel and handed out the rest of
the kernel's BSS as free memory. A program could read and write it, and the
loader cleared it first.

| Entry | End it passed |
|---|---|
| `desktop_e2e`, `fs_elf_exec_smoke`, `fs_exec_general_ring3`, `fs_exec_prod_ring3`, `ring3_smoke` | 0x14000000 |
| `fs_exec_clang_stream_ring3`, `fs_exec_stream_ring3`, `ssh_ring3`, `ssh_ring3_clang` | 0x18000000 |
| `os_entry`, `q35_pure_nvme_perf`, `usb_xhci_probe` | 0x2000000 |
| `memory_leveling_qemu` | 0xF800000 |
| `gui_entry_desktop` | end of the C heap; the boot stack is above it |

With the default 512 MiB kernel heap and `linker.ld` the image really ends near
0x2A000000 (`ring3_smoke`: 0x29FE8000). Seen before the fix:
`fs_elf_exec_smoke` ran its program on page tables at 0x14019000, inside the
kernel heap; the desktop had its page tables inside the boot-stack area.

## Fix

All of them pass `boot_kernel_end()`, the linker's `_kernel_end`.
`test/01_unit/os/kernel/memory/x86_64_entry_kernel_end_spec.spl` fails when an
entry passes anything else. `check-simpleos-x86_64-user-range.shs` allocates
every frame of three memory layouts and counts none inside the kernel.

`fs_exec`, `nvfs_positioned`, `filesystem_servers` and `harden_probe` had the
right end, but declared `_get_kernel_end` themselves. That clashes with the
declaration in `mmio_hardware.spl` and the build failed. They now call
`boot_kernel_end()` too.

The allocator does not check the end itself: it is shared with other
architectures and with hosted specs, which have no such linker symbol.

## 512 MiB of RAM is not enough with `linker.ld`

With the default heap the boot stack lies above 512 MiB, so such a kernel stops
before its first serial byte. Measured on `ring3_smoke` only: 0 bytes at
`-m 512M`, passes at `-m 2G`. A smaller heap may fit. The launch settings of the entries above, of `fs_exec_entry` and of
`harden_probe_entry` now use 2 GiB.

## Still open

- Other x86-64 launch settings keep 512 MiB or less and were not tested:
  `gpu_test`, `tools_test`, `fs_test`, `browser_soft`, `browser_probe`,
  `desktop_probe` and `toolchain_vfs_probe` in
  `src/os/_QemuRunner/runner_targets.spl`, and the `x64-*` scenarios in
  `src/os/_QemuRunner/scenario_catalog.spl`.
- These entries do not compile, with or without this change, so the new end was
  not run there: `os_entry` (`_write_error` in `system_tools.spl`),
  `usb_xhci_probe` (`xhci_driver.spl`), `desktop_e2e` (`vfs_mounted`),
  `memory_leveling_qemu` (missing imports) and `filesystem_servers`
  (`x86_64_authenticated_media_fixture.spl`).
- Booted with the fix but not compared with a boot of the old kernel:
  `fs_exec_prod_ring3`, `fs_exec_clang_stream_ring3`, `ssh_ring3`,
  `q35_pure_nvme_perf`, `harden_probe`, `fs_exec`, `nvfs_positioned`.
  `ssh_ring3_clang` was only built.
- `nvfs_positioned` builds again and sets up its memory, then faults in the
  NVMe driver.
