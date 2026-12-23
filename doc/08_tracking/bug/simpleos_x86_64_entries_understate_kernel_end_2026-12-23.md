# x86-64 example kernels give programs the kernel's own memory

Status: OPEN. Kind: security, kernel memory corruption.

These entries call `pmm_init_identity_range` with a fixed kernel end of
0x14000000 or 0x18000000 (all in `examples/09_embedded/simple_os/arch/x86_64/`):
`desktop_e2e_entry`, `fs_elf_exec_smoke_entry`, `fs_exec_clang_stream_ring3_entry`,
`fs_exec_general_ring3_entry`, `fs_exec_prod_ring3_entry`,
`fs_exec_stream_ring3_entry`, `ring3_smoke_entry`, `ssh_ring3_clang_entry`,
`ssh_ring3_entry`.

With the default 512 MiB kernel heap (`SIMPLEOS_BAREMETAL_HEAP_BYTES`) the
kernel image ends near 0x29800000. The page allocator therefore hands out the
upper part of the kernel's BSS as free memory. A program can then read and
write it, and the loader clears it first.

Seen 2026-12-23 in `user_range_probe_entry.spl` with the same fixed end: a
launch with the 512 MiB program heap cleared kernel data and the kernel
faulted. That probe now uses the real end for its launches.

Fix: pass `boot_kernel_end()`, as `hello_world_ovmf_entry.spl` does. Entries
with 512 MiB of RAM (`ring3_smoke`, `desktop_e2e`) also need a smaller kernel
heap or more RAM. Better: `pmm_init_identity_range` refuses an end below the
real one.
