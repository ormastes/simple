# SimpleOS: some elements of a `[u32]` list are one eighth of their value

- Status: OPEN. x86_64: repaired in the source, not proven in the guest.
  riscv64: not repaired.
- Found: 2026-12-23
- Severity: wrong pixels and wrong numbers, without any message.

`list.push(x)` on a `[u32]` stores into free capacity directly. Only when the
list must grow does compiled code call `rt_typed_words_u32_push`, and it passes
the raw number. The function treated it as a tagged value and shifted it right by
three. So exactly the elements at which a list grows were wrong: 16, 128, 256,
512 and so on for a list that starts with room for 16.

It showed as thin dark rings and lines in the theme's wallpaper, where the
colours of a gradient come from a list of 1025 entries. Every other `[u32]` list
built with `push` had the same fault, so pixel hashes from earlier SimpleOS
kernels are not a valid reference.

| Architecture | File | State |
|---|---|---|
| x86_64 | `arch/x86_64/boot/rt_extras.c` | repaired |
| riscv64 | `arch/riscv64/boot/baremetal_stubs.c`, `baremetal_runtime_network_tail.inc.c` | same fault, open |
| arm64, aarch64 | `baremetal_stubs.c`, `freestanding_runtime.c` | take the raw value |
| arm32 | `baremetal_stubs.c` | accepts both forms and guesses, not checked |

Test: `test/01_unit/os/x86_64_boot_runtime_contract_test.shs`, "typed push". It
fails without the repair and passes with it.

Other element types, 2026-12-23: 300 pushes each of u8, i8, u16, i16, i32, u64,
i64, f32, f64 and bool gave correct values in the x86_64 kernel code run as a
Linux process. Only `[u32]` had the fault.
