# bugclose-q1: values on 32-bit targets, and the arm32 filesystem-exec kernel (2026-12-24)

Host: linux_aarch64, clang and lld 23.1.0, QEMU TCG.

## Value fixture

`test/fixtures/compiler/llvm_32bit_slots/value_cases.spl` has 21 checks of arrays,
enums, optionals and closures. `run.shs` runs them in the lanes `v-host`, `v-arm`
and `v-rv32`, the 32-bit lanes once with a raw and once with a tagging allocator.

| Compiled by | aarch64 | arm32 | riscv32 |
|---|---|---|---|
| LLVM IR from the current compiler source, run by the seed | 21 right | 21 right | 21 right |
| the same with the two `rt_enum_new` registrations removed | 21 right | 7 wrong | 7 wrong |
| Stage 2 S2C (`e5941fe64de1`, source 52511d7e419), `run.shs` | 21 right | does not compile | does not compile |

S2C is older than both 32-bit fixes, so its 32-bit result is expected. The 32-bit
lanes of `run.shs` were therefore never green with a self-hosted compiler; for the
first two rows clang compiled the IR and the same runtime and link steps were used.

## Compiler declarations against the C boot files

The runtime functions that the LLVM backend declares were compared with their C
definitions in simple-os 590efb4, by the position of each argument: 30 functions
on arm32, 30 on x86_32, 3 on riscv32. One fault: `rt_string_new` on riscv32 read the
length from the wrong registers. Fix and row are in simple-os
(`simpleos_riscv32_string_new_length_in_wrong_register_2026-12-24`). `rt_panic` and
`rt_closure_new` take fewer arguments in C than the compiler passes (arm32, x86_32).

## arm32 filesystem-exec kernel

Tree d4989f442ae, S2C, boot files of simple-os 590efb4, FAT32 image with
`FSEXEC.ELF`, QEMU virt with cortex-a15, kernel placed by the loader device.

The entry was a copy of `fs_exec_entry.spl` with three changes: the unused import of
`arm32_canonical_vfs_boot_v1` is left out (it brings in 555 files, and the build
passed its time limit), `rt_arm32_nvfs_probe` is declared (S2C refuses the entry
without it), and one failure message has no interpolated value (the boot runtime
lacks the text functions). `spl_start` was aliased on the link line.

| C parameters of the two self tests | Serial output, last lines |
|---|---|
| `uint32_t` (current) | `FS_PROGRAM_END rc=37 reaped=true generation=exact stale=denied`, `ARM32_CONTEXT_ROUNDTRIP_OK r4=50 rc=41`, `TEST PASSED` |
| 64-bit (as before the fix) | `[arm32-user] exact reap failed`, `TEST FAILED` |

This is not real-firmware or board evidence.
