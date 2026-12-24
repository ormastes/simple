# Verification-pending rows, lane D, batch 3 (2026-12-24, linux_aarch64)

S2C, S2A, the seed and the commands `run`, `llvm` and `cranelift` are those of `vpclean_r2d_batch2_2026-12-24.md`. Each receipt names
the head of the lane branch at which its spec ran.

## Closed

### `simpleos_x86_32_entry_and_syscall_symbols_not_exported_2026-12-23`

`native-build --backend llvm --target i686-unknown-none --entry-closure --entry <entry>` of S2C, linked with the boot files of the kernel
(`crt0.s`, `enter_user_first.s`, `baremetal_stubs.c`, compiled by clang 23) and its `linker.ld`; then `qemu-system-i386 -machine pc
-cpu qemu32 -m 128M -kernel <elf>`, TCG. QEMU only: no firmware boot and no board.

| Entry | Sources with the repair (`53610659df2`) | Sources of `7aea5901c5c~1` |
|---|---|---|
| `browser_probe` | `[probe browser-x86] spl_start` | `No spl_start() found (weak symbol)` |
| `int80_probe` | `[int80 probe] brk ok` | the same |
| `int80_syscall_probe` | `[int80 syscall] brk ok` | the same |
| `int80_process_shell_probe` | `create ok`, `brk ok`, `reboot ok`, `diagnostics ok`, `smoke ok`, `shell-smoke ok` | the same |

Every kernel with the repair ends with `spl_start() returned` and `x86_32 boot complete`.

## Open again

`llvm_nested_array_literal_keeps_wide_elements_2026-12-23`: `narrow_field_push.spl`, linked runs. A push, an insert and an index store
into a field `xs: [i32]` keep the wide value on release sources (`c4b42024e6e`, llvm) and on S2C (llvm, cranelift):
`push [1, 4294967297]`, `insert [4294967297, 1]`, `store [4294967297]`, `bytes [1, 44]`.

`native_primitive_to_i64_ufcs_collision_2026-07-24`, now P1: `imported_enum_method/main.spl`, linked runs, right is `5 6 8`:

| Compiler | Printed |
|---|---|
| release sources `317739d6e09`, lowered by the seed, llvm | `187650244154017 6 187650244156177` |
| S2C, llvm | `187651152368289 6 187651152370449` |
| S2C, cranelift | `187651055927969 6 187651055930129` |
| S2A, llvm | `187650898616993 6 187650898619153` |

The cause and the list of method names in the row come from lane C1.
