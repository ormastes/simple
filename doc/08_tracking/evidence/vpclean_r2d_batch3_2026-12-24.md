# Verification-pending rows, lane D, batch 3 (2026-12-24, linux_aarch64)

S2C, S2A, the seed and the commands `run`, `llvm` and `cranelift` are those of `vpclean_r2d_batch2_2026-12-24.md`. Each receipt names
the head of the lane branch at which its spec ran.

## Closed

`selfhosted_run_u8_sum_not_wrapped_2026-12-23`: its runs are in the table of `vpclean_r2d_batch2_2026-12-24.md`.

## Held

`inline_asm_new_always_x86_64_2026-12-23`: no compiler with the repair compiled in was run. S2C has neither `21bbb2b96f9` nor
`81fc3d056c1`; it interpreted the repaired sources of the checkout (4 of 4 and 4 of 4), and so did the seed. The row waits for an
admitted Stage 2 whose source contains both.

### `simpleos_x86_32_entry_and_syscall_symbols_not_exported_2026-12-23`

`native-build --backend llvm --target i686-unknown-none --entry-closure --entry <entry>` of S2C, linked with the boot files of the kernel
(`crt0.s`, `enter_user_first.s`, `baremetal_stubs.c`, compiled by clang 23) and its `linker.ld`; then `qemu-system-i386 -machine pc
-cpu qemu32 -m 128M -kernel <elf>`, TCG. `-kernel` is no firmware boot: i686 has no
firmware lane and no board run, see `baremetal_i686_no_real_firmware_boot_lane_2026-11-16`, open in the simple-os repository.

| Entry | Sources with the repair (`53610659df2`) | Sources of `7aea5901c5c~1` |
|---|---|---|
| `browser_probe` | `[probe browser-x86] spl_start` | `No spl_start() found (weak symbol)` |
| `int80_probe` | `[int80 probe] brk ok` | the same |
| `int80_syscall_probe` | `[int80 syscall] brk ok` | the same |
| `int80_process_shell_probe` | `create ok`, `brk ok`, `reboot ok`, `diagnostics ok`, `smoke ok`, `shell-smoke ok` | the same |

Every kernel with the repair ends with `spl_start() returned` and `x86_32 boot complete`.

Held: `os_entry`, the sixth entry of the row, was not built with S2C yet and has no row of its own. `wm_host_seam` has one:
`llvm_32bit_target_i64_struct_field_one_word_2026-12-23`.

## Open again

`llvm_nested_array_literal_keeps_wide_elements_2026-12-23`: `narrow_field_push.spl`, linked runs. A push, an insert and an index store
into a field `xs: [i32]` keep the wide value on release sources (`c4b42024e6e`, llvm) and on S2C (llvm, cranelift):
`push [1, 4294967297]`, `insert [4294967297, 1]`, `store [4294967297]`, `bytes [1, 44]`.
The seed with `run`, `run --interpret` or `run --mode=jit` prints the same. With `run --mode=interpreter` it prints
`push [1, 4294967297]`, `insert [4294967297, 1]`, `store [1]`, `bytes [1, 300]`; the last one should be `[1, 44]`.
`run` of S2C prints `push [1, 1]`, `insert [1, 1]`, `store [4294967297]`, `bytes [1, 44]`.

`native_primitive_to_i64_ufcs_collision_2026-07-24`, now P1: `imported_enum_method/main.spl`, linked runs, right is `5 6 8`:

| Compiler | Printed |
|---|---|
| release sources `317739d6e09`, lowered by the seed, llvm | `187650244154017 6 187650244156177` |
| S2C, llvm | `187651152368289 6 187651152370449` |
| S2C, cranelift | `187651055927969 6 187651055930129` |
| S2A, llvm | `187650898616993 6 187650898619153` |

The cause and the list of method names in the row come from lane C1.
